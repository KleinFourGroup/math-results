import ClosureSystems.Finner
import ClosureSystems.G2Product
/-! Well below the middle, the one-star Finner estimate has an
exponentially small excess over the full upper row. All quantities
are the project's Zlev and the two adjacent binomial coefficients. -/
open Finset Real G2Product
namespace LowerRankFar
variable {α : Type} [Fintype α] [DecidableEq α]

lemma zlev (i : ℕ) : (Zlev α i:ℝ)=2^((Fintype.card α).choose i)*Finner.Zr α i := by
  unfold Zlev Finner.Zr; push_cast; rw [mul_sum]
  apply sum_congr rfl; intro D _
  have le := card_hubsAt_le (α:=α) i D
  rw [pow_sub₀ _ (by norm_num) le]
  change _ = _*((1/2:ℝ)^#(hubsAt i D))
  simp only [one_div,inv_pow]

lemma growth {L : ℕ} (large : 64≤L) : (L+1)^8≤2^L := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le large
  clear large
  induction t with
  | zero => decide
  | succ t ih =>
    rw [Nat.add_succ,pow_succ]
    apply le_trans _ (Nat.mul_le_mul_right _ ih)
    change (64+t+1+1)^8 ≤ (64+t+1)^8*2
    ring_nf; omega

lemma nontiny {n k L i : ℕ} (ev : n=2*k) (upper : n<(L+1)^2) (large : 64≤L)
    (below : i+L<k) : n^4≤2^(n-i-(i+1)) := by
  calc
    _ ≤ ((L+1)^2)^4 := Nat.pow_le_pow_left upper.le _
    _ = (L+1)^8 := by ring
    _ ≤ 2^L := growth large
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem far {n i : ℕ} (ground : Fintype.card α=n) (np : 1≤n) (below : i+1 ≤ n-i)
    (sparse : n^4≤2^(n-i-(i+1))) :
    logb 2 (Zlev α i:ℝ) ≤ (n.choose (i+1):ℝ)+4*(n.choose (n/2):ℝ)/(n:ℝ)^3 := by
  let d := n-i; let r := i+1; let a := d-r
  let P : ℝ := n.choose i; let Q : ℝ := n.choose (i+1); let K : ℝ := n.choose (n/2)
  let T : ℝ := (2:ℝ)^a
  let z := Finner.Zr α i
  have nr : (1:ℝ)≤n := by exact_mod_cast np
  have nr0 : (0:ℝ)<n := by linarith
  have rp : (0:ℝ)<r := by dsimp [r]; positivity
  have dr : (d:ℝ)≤n := by exact_mod_cast Nat.sub_le n i
  have dp : (a:ℝ)=(d:ℝ)-r := Nat.cast_sub below
  have rc : Q*(r:ℝ)=P*(d:ℝ) := by dsimp [Q,P,r,d]; exact_mod_cast Nat.choose_succ_right_eq n i
  have pp : 0≤P := by positivity
  have pk : P≤K := by dsimp [P,K]; exact_mod_cast Nat.choose_le_middle i n
  have fp := Finner.g4 (α:=α) i
  rw [ground] at fp
  have zpos : 0<z := by
    apply sum_pos'; · intros; positivity
    refine ⟨∅,mem_powerset.mpr (empty_subset _),?_⟩; positivity
  have tp : 0<T := by positivity
  have mul : (2:ℝ)^d*(1/2:ℝ)^r=T := by
    dsimp [T,a,d,r]; rw [pow_sub₀ _ (by norm_num) below]; simp [one_div]
  have small : (1:ℝ)+d+(2^d-1-(d:ℝ))*(1/2:ℝ)^r ≤ T*(1+(1+(d:ℝ))/T) := by
    have m := mul_le_mul_of_nonneg_right (show (2:ℝ)^d-1-(d:ℝ) ≤ (2:ℝ)^d by linarith only [show (0:ℝ)≤d by positivity]) (show 0≤(1/2:ℝ)^r by positivity)
    rw [mul] at m; field_simp; linarith only [m]
  have xpos : 0≤(1:ℝ)+d+(2^d-1-(d:ℝ))*(1/2:ℝ)^r := by
    have p2 : d+1≤2^d := Nat.lt_two_pow_self
    have h : (d:ℝ)+1≤(2:ℝ)^d := by exact_mod_cast p2
    nlinarith only [mul_nonneg (by linarith only [h] : 0≤(2:ℝ)^d-1-(d:ℝ)) (show 0≤(1/2:ℝ)^r by positivity),show (0:ℝ)≤d by positivity]
  rw [←Nat.cast_add_one] at fp
  change z ≤ ((1:ℝ)+d+(2^d-1-(d:ℝ))*(1/2:ℝ)^r)^(P/(r:ℝ)) at fp
  have h := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) zpos (fp.trans (rpow_le_rpow xpos small (by positivity)))
  rw [logb_rpow_eq_mul_logb_of_pos (by positivity),logb_mul tp.ne' (by positivity)] at h
  have logT : logb 2 T=a := by rw [show T=(2:ℝ)^a from rfl,logb_pow,logb_self_eq_one (by norm_num),mul_one]
  have l2 := Real.log_two_gt_d9
  have er : logb 2 (1+(1+(d:ℝ))/T) ≤ 2*((1+(d:ℝ))/T) := by
    rw [logb,div_le_iff₀ (by positivity)]
    have pos : 0≤(1+(d:ℝ))/T := by positivity
    nlinarith only [log_le_sub_one_of_pos (show 0<1+(1+(d:ℝ))/T by positivity),
      mul_nonneg pos (by linarith only [l2] : 0≤2*log (2:ℝ)-1)]
  rw [logT,dp] at h
  have es := mul_le_mul_of_nonneg_left er (div_nonneg pp rp.le)
  have tv : (n:ℝ)^4≤T := by dsimp [T,a,r,d]; exact_mod_cast sparse
  have r1 : (1:ℝ)≤r := by exact_mod_cast (show 1≤r by dsimp [r]; omega)
  have pR : P/(r:ℝ)≤K := by apply le_trans _ pk; rw [div_le_iff₀ rp]; nlinarith only [mul_nonneg pp (sub_nonneg.mpr r1)]
  have e : 2*((1+(d:ℝ))/T) ≤ 4/(n:ℝ)^3 := by
    rw [←mul_div_assoc,div_le_div_iff₀ tp (by positivity)]
    have den := mul_le_mul_of_nonneg_right (show 2*(1+(d:ℝ))≤4*(n:ℝ) by linarith) (show 0≤(n:ℝ)^3 by positivity)
    nlinarith only [den,tv]
  have e' := mul_le_mul pR e (by positivity) (show 0≤K by positivity)
  have main : P/(r:ℝ)*((d:ℝ)-r)=Q-P := by field_simp; linarith only [rc]
  rw [zlev,logb_mul (by positivity) zpos.ne',logb_pow,logb_self_eq_one (by norm_num),mul_one,ground]
  change P+logb 2 z ≤ Q+4*K/(n:ℝ)^3
  simp only [mul_add] at h
  simp only [div_eq_mul_inv] at h main es e' ⊢
  linarith only [h,main,es,e']

end LowerRankFar
