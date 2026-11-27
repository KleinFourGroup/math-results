import ClosureSystems.PositiveSliceProjection
import ClosureSystems.SharpSquareRootBlock
/-! A positive-coordinate shift contracts the whole tail after the
square-root band. All counts refer to completed closed families. -/
open Finset Real Davis G2Product BlockFactor PositiveSliceProjection
open scoped Classical
namespace DisplacedUpperTail
variable {α : Type} [Fintype α] [DecidableEq α]

theorem shift {c r : ℕ} {v : ℝ} (base : ∀ (β : Type) [Fintype β] [DecidableEq β],
    Fintype.card β=2*c → logb 2 (NK β c:ℝ) ≤ ((2*c).choose c:ℝ)*v)
    (ground : Fintype.card α=r+c) (lo : c≤r) :
    logb 2 (NK α r:ℝ) ≤ ((r+c).choose r:ℝ)*v := by
  induction r generalizing α with
  | zero =>
    have eq : c=0 := by omega
    subst c; exact base α (by omega)
  | succ r ih =>
    by_cases eq : c=r+1
    · subst c; simpa only [two_mul] using base α (by omega)
    have step := PositiveSliceProjection.step (α:=α) (r:=r+1) (by omega)
      (M:=((r+c).choose r:ℝ)*v) (fun x => by
        simpa only [Nat.add_sub_cancel] using ih (α:=Rest x) (by rw [rest_card,ground]; omega) (by omega))
    have eq' : (Fintype.card α:ℝ)*((r+c).choose r:ℝ)=((r+1+c).choose (r+1):ℝ)*(r+1:ℕ) := by
      exact_mod_cast (show Fintype.card α*(r+c).choose r=(r+1+c).choose (r+1)*(r+1) by
        rw [ground,show r+1+c=r+c+1 by omega,Nat.add_one_mul_choose_eq])
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<(r+1:ℕ) by positivity)
    apply step.trans
    exact le_of_eq (by rw [←mul_assoc,eq']; ring)

lemma normalized (a : ℕ) (ap : 0<a) :
    (NK α a:ℝ)=(2:ℝ)^((Fintype.card α).choose a)*Om α a := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ap.ne'
  rw [lemma0]; push_cast; unfold Om; rw [mul_sum]
  apply sum_congr rfl; intro U _
  have sub : forced (i+1) U ⊆ (univ : Finset α).powersetCard (i+1) := by
    intro p hp; exact mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp hp).2⟩
  have le := card_le_card sub; rw [card_powersetCard,card_univ] at le
  rw [wt,pow_sub₀ _ (by norm_num) le]; simp only [one_div,inv_pow]

lemma om_pos (a : ℕ) : 0<Om α a := by
  apply sum_pos'; · exact fun U _ => (wt_pos a U).le
  exact ⟨∅,mem_upperFams.mpr (by simp [UpperClosed]),wt_pos a ∅⟩

lemma log_NK (a : ℕ) (ap : 0<a) :
    logb 2 (NK α a:ℝ)=(Fintype.card α).choose a+logb 2 (Om α a) := by
  rw [normalized a ap,logb_mul (by positivity) (om_pos a).ne',logb_pow,logb_self_eq_one (by norm_num),mul_one]

theorem contraction {n k L : ℕ} (ev : n=2*k) (sq : L^2≤n) (up : n<(L+1)^2)
    (big : 1024≤n) :
    ((n.choose (k+L):ℕ):ℝ)*(n:ℝ) ≤ (3/4:ℝ)*(n.choose k:ℝ)*(2*(k-L):ℕ) := by
  have s : 32*L≤n := by by_cases h : L≤32 <;> nlinarith
  have le : L≤k := by omega
  have p : 0<k := by omega
  have rat := BinomRatio.binom_ratio (show 1≤k by omega) L le
  rw [←ev] at rat
  have nr : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have nr' : (n:ℝ)=2*k := by exact_mod_cast ev
  have low : 2*n≤3*L^2 := by
    by_cases h : 8≤L
    · nlinarith [Nat.mul_le_mul_right L h]
    · have := Nat.pow_le_pow_left (show L+1≤8 by omega) 2; omega
  have lr : 2*(n:ℝ) ≤ 3*(L:ℝ)^2 := by exact_mod_cast low
  have rr : (2:ℝ)/3≤(L:ℝ)^2/(2*k) := by rw [←nr',le_div_iff₀ nr]; linarith
  have bank := mul_le_mul_of_nonneg_left rr (show 0≤(n.choose (k+L):ℝ) by positivity)
  have bins : 5*(n.choose (k+L):ℝ)≤3*(n.choose k:ℝ) := by linarith only [bank,rat]
  have sz : 4*n ≤ 5*(2*(k-L)) := by omega
  have sz' : 4*(n:ℝ)≤5*((2*(k-L):ℕ):ℝ) := by exact_mod_cast sz
  have aa := mul_le_mul_of_nonneg_right bins nr.le
  have bb := mul_le_mul_of_nonneg_left sz' (show 0≤(n.choose k:ℝ) by positivity)
  nlinarith only [aa,bb]
end DisplacedUpperTail
