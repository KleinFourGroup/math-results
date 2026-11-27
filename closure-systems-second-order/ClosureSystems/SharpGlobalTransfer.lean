import ClosureSystems.PolynomialWindowPrices
import ClosureSystems.LowerRankFar
import ClosureSystems.LowerRankProduct
import ClosureSystems.SharpUpperHalf
import ClosureSystems.ThetaLower
import ClosureSystems.ThetaParity
/-! The sharp secondary order for the original count of all labelled
intersection-closed families on a finite set. All lower-rank holes
and both parities are included. The constants are absolute. -/
open Finset Real G2Product PolynomialWindowScales
namespace SharpGlobalTransfer
noncomputable def start : ℕ := max ((threshold 4)^100) 100000
noncomputable def evenConstant : ℝ := SharpUpperHalf.constant+100000000000000000
lemma nonneg : 0≤evenConstant := by unfold evenConstant; linarith only [SharpUpperHalf.nonneg]

theorem even_bound {n k : ℕ} (ev : n=2*k) (big : start≤n)
    (nearRow : ∀ a : ℕ, n≤3*(a+1) → n≤3*(n-(a+2)) → a+2≤n-(a+1) → 3*(n-(a+1))≤4*(a+2) →
      logb 2 (Zlev (Fin n) (a+1):ℝ) ≤ (n.choose (a+2):ℝ)+400000*(n.choose (n/2):ℝ)/((n:ℝ)*sqrt n)+
      (if n-(a+1)-(a+2)<200000000 then 400000000*(n.choose (n/2):ℝ)/n else 0)) :
    logb 2 (Davis.N n:ℝ)-(n.choose k:ℝ) ≤ (n.choose k:ℝ)*evenConstant/n := by
  let L := n.sqrt
  let K : ℝ := n.choose k
  have ge : 100000≤n := (le_max_right _ _).trans big
  have large : (threshold 4)^100≤n := (le_max_left _ _).trans big
  have sq : L^2≤n := by simpa [L,pow_two] using Nat.sqrt_le n
  have up : n<(L+1)^2 := by simpa [L,pow_two] using Nat.lt_succ_sqrt n
  have lp : 64≤L := by by_contra! h; have ub := Nat.pow_le_pow_left (by omega : L+1≤64) 2; omega
  have len : 32*L≤n := (Nat.mul_le_mul_right L (by omega : 32≤L)).trans (by simpa [pow_two] using sq)
  have mid : n/2=k := by omega
  have nr : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have nrp : (0:ℝ)<n := by linarith only [nr]
  let f := 4*K/(n:ℝ)^3
  let e := 400000*K/((n:ℝ)*sqrt n)
  let g := 400000000*K/(n:ℝ)
  let v := 200000000
  have row (i : ℕ) (hit : i∈range k) : logb 2 (Zlev (Fin n) i:ℝ)-(n.choose (i+1):ℝ) ≤
      f+(if k ≤ i+L then e else 0)+(if k ≤ i+v then g else 0) := by
    have ik := mem_range.mp hit
    by_cases near : k ≤ i+L
    · have ip : 0 < i := by omega
      obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ip.ne'
      have h := nearRow a
        (by omega : n≤3*(a+1)) (by omega : n≤3*(n-(a+2))) (by omega : a+2≤n-(a+1))
        (by omega : 3*(n-(a+1))≤4*(a+2))
      rw [mid] at h; rw [if_pos near]
      have fnn : 0≤f := by positivity
      have gnn : 0≤g := by positivity
      by_cases thin : n-(a+1)-(a+2)<200000000
      · have inrange : k ≤ a.succ+v := by dsimp [v]; omega
        rw [if_pos thin] at h; rw [if_pos inrange]
        dsimp only [K,f,e,g] at *; linarith only [h,fnn]
      · rw [if_neg thin] at h
        split <;> dsimp only [K,f,e,g] at * <;> linarith only [h,fnn,gnn]
    · have h := LowerRankFar.far (α:=Fin n) (Fintype.card_fin n) (by omega) (by omega : i+1≤n-i)
        (LowerRankFar.nontiny ev up lp (by omega : i+L<k))
      rw [mid] at h; rw [if_neg near]
      have gnn : 0≤g := by positivity
      split <;> dsimp only [K,f,g] at * <;> linarith only [h,gnn]
  have sum := sum_le_sum (s:=range k) row
  simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at sum
  have tc := LowerRankProduct.tail_cost k L (e:=e) (by positivity)
  have tu := LowerRankProduct.tail_cost k v (e:=g) (by positivity)
  have lreal : (L:ℝ) ≤ sqrt (n:ℝ) := (le_sqrt (by positivity) nrp.le).mpr (by exact_mod_cast sq)
  have leq : sqrt (n:ℝ)*e=400000*K/n := by dsimp [e]; field_simp
  have tce := (mul_le_mul_of_nonneg_right lreal (show 0≤e by positivity)).trans_eq leq
  have sn : (k:ℝ)≤(n:ℝ)^2 := by
    have h : (k:ℝ)≤n := by exact_mod_cast (show k≤n by omega)
    nlinarith only [h,mul_nonneg nrp.le (sub_nonneg.mpr nr)]
  have fe : (k:ℝ)*f ≤ 4*K/n := by
    dsimp [f]; rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) nrp]
    have p := mul_le_mul_of_nonneg_right sn (show 0≤4*K*(n:ℝ) by positivity)
    linarith only [p]
  have kp : 0<k := by omega
  have top := SharpUpperHalf.completed ev (by omega) (Fin n) (Fintype.card_fin n)
  have prod := LowerRankProduct.product (n:=n) (k:=k) (by omega) kp
  have extra : 0≤K/(n:ℝ) := by positivity
  change logb 2 (Davis.N n:ℝ)-K ≤ K*evenConstant/n
  change _ ≤ K*(1+SharpUpperHalf.constant/n) at top
  have vlast : (v:ℝ)*g=80000000000000000*K/n := by norm_num [v,g] <;> ring
  rw [vlast] at tu
  unfold evenConstant
  simp only [div_eq_mul_inv] at top extra tu tce fe ⊢
  linarith only [prod,top,sum,tc,tu,tce,fe,extra]

theorem theta (upper : ∀ {n k : ℕ}, n=2*k → start≤n →
    logb 2 (Davis.N n:ℝ)-(n.choose k:ℝ) ≤ (n.choose k:ℝ)*evenConstant/n) : ∃ (n₀ : ℕ) (C : ℝ), 0<C ∧ ∀ n≥n₀,
    let K : ℝ := n.choose (n/2)
    K+K/(n+2) ≤ logb 2 (Davis.N n:ℝ) ∧ logb 2 (Davis.N n:ℝ) ≤ K+C*K/n := by
  refine ⟨start+2,2*evenConstant+1,by linarith only [nonneg],?_⟩
  intro n big
  let k := n/2
  have kp : 0<k := by dsimp [k]; omega
  refine ⟨ThetaLower.lower_log n (by omega),?_⟩
  have ge : start≤2*k := by dsimp [k]; omega
  have h := upper (k:=k) rfl ge
  have sp : (0:ℝ)<2*(k:ℝ) := by exact_mod_cast (show 0<2*k by omega)
  by_cases ev : n=2*k
  · have hr : (n:ℝ)=2*(k:ℝ) := by exact_mod_cast ev
    change logb 2 (Davis.N n:ℝ) ≤ (n.choose k:ℝ)+(2*evenConstant+1)*(n.choose k:ℝ)/n
    rw [ev]; push_cast at h ⊢
    have extra : 0≤((2*k).choose k:ℝ)/(2*(k:ℝ)) := by positivity
    have ce := mul_nonneg nonneg extra
    simp only [div_eq_mul_inv] at *; linarith only [h,extra,ce]
  · have odd : n=2*k+1 := by dsimp [k] at ev ⊢; omega
    have o := ThetaParity.transfer_profile k kp evenConstant nonneg (by push_cast at h; exact h)
    change logb 2 (Davis.N n:ℝ) ≤ (n.choose k:ℝ)+(2*evenConstant+1)*(n.choose k:ℝ)/n
    rw [odd]; push_cast; simp only [div_eq_mul_inv] at o ⊢; linarith only [o]

end SharpGlobalTransfer
