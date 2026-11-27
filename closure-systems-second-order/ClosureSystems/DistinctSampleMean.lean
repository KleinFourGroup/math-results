import ClosureSystems.DistinctSampleMGF

/-! In a uniform size-s sample, the mean of a product of nonnegative
weights is at most twice the s-th power of the full mean if 2s² ≤ r.
The factor two accounts for sampling distinct facets. -/
open Finset Real DistinctSampleMGF
open scoped Classical
namespace DistinctSampleMean
variable {V : Type*} [DecidableEq V]

lemma collision {r s : ℕ} (rp : 0 < r) (small : 2*s^2 ≤ r) :
    (r:ℝ)^s ≤ 2*(r.descFactorial s:ℝ) := by
  have rr : (0:ℝ)<r := by exact_mod_cast rp
  have sn : s ≤ r := by nlinarith [Nat.le_mul_self s]
  have sr : (s:ℝ) ≤ r := by exact_mod_cast sn
  have sc : 2*(s:ℝ)^2 ≤ r := by exact_mod_cast small
  have br := one_add_mul_le_pow (show -2 ≤ -(s:ℝ)/r by rw [le_div_iff₀ rr]; linarith) s
  have den : (1:ℝ) ≤ 2*(1+ (s:ℝ)*(-(s:ℝ)/r)) := by
    field_simp; nlinarith only [sc]
  have norm : (1:ℝ) ≤ 2*(1+ (-(s:ℝ)/r))^s := den.trans (mul_le_mul_of_nonneg_left br (by norm_num))
  have mul := mul_le_mul_of_nonneg_right norm (pow_nonneg rr.le s)
  rw [one_mul,mul_assoc,← mul_pow] at mul
  have eq : (1+ -(s:ℝ)/r)*r = ((r-s:ℕ):ℝ) := by
    rw [Nat.cast_sub sn]; field_simp; ring
  rw [eq] at mul
  have low : (r-s)^s ≤ r.descFactorial s := (Nat.pow_le_pow_left (by omega : r-s≤r+1-s) s).trans (Nat.pow_sub_le_descFactorial r s)
  exact mul.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast low) (by norm_num))

theorem product_bound (S : Finset V) (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    {s : ℕ} (hp : 0 < #S) (small : 2*s^2 ≤ #S) {b : ℝ} (hb : 0 ≤ b)
    (avg : ∑ v ∈ S, w v ≤ (#S:ℝ)*b) :
    elementary S s w ≤ 2*((#S).choose s:ℝ)*b^s := by
  have pos : (0:ℝ) < s.factorial := by exact_mod_cast Nat.factorial_pos s
  have h := bound S w hw s
  have scale := collision hp small
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul] at scale
  have raised := pow_le_pow_left₀ (sum_nonneg (fun v _ => hw v)) avg s
  rw [mul_pow] at raised
  have bd := h.trans (raised.trans (mul_le_mul_of_nonneg_right scale (pow_nonneg hb _)))
  apply le_of_mul_le_mul_left _ pos
  apply bd.trans_eq
  ring

end DistinctSampleMean
