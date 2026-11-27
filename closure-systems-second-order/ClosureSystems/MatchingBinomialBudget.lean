import ClosureSystems.LeafMatchingCount

/-! The initial binomial sum is bounded by y^j exp(x/y) for all positive
y at least one, including budgets j larger than the number of edges. -/
open Finset Real LeafMatchingCount
namespace MatchingBinomialBudget

theorem tilt (x j : ℕ) {y : ℝ} (hy : 1≤y) :
    (initialSum x j:ℝ) ≤ y^j*exp ((x:ℝ)/y) := by
  let z := y⁻¹
  have y0 : 0<y := by linarith
  have z0 : 0<z := inv_pos.mpr y0
  have z1 : z≤1 := inv_le_one_of_one_le₀ hy
  let h := fun i : ℕ => (x.choose i:ℝ)*z^i
  have each (i : ℕ) (hi : i∈range (j+1)) : (x.choose i:ℝ)*z^j ≤ h i := by
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one z0.le z1 (by simpa [Nat.lt_succ_iff] using hi)) (by positivity)
  have partialbd := sum_le_sum each
  rw [← sum_mul] at partialbd
  have extend : ∑ i ∈ range (j+1), h i ≤ ∑ i ∈ range (x+1), h i := by
    by_cases hj : j≤x
    · exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun i _ _ => by dsimp [h]; positivity)
    · apply Eq.le
      symm; apply sum_subset (range_mono (by omega))
      intro i _ hi; simp only [mem_range,not_lt] at hi
      have hx : x < i := by omega
      simp [h,Nat.choose_eq_zero_of_lt hx]
  have bin : (∑ i ∈ range (x+1), h i)=(1+z)^x := by
    rw [show 1+z=z+1 by ring,add_pow]
    apply sum_congr rfl; intro i _; simp [h,mul_comm]
  have pw := pow_le_pow_left₀ (by linarith : 0≤1+z) (by linarith [add_one_le_exp z] : 1+z≤exp z) x
  rw [← exp_nat_mul] at pw
  have final := partialbd.trans (extend.trans (bin.le.trans pw))
  have cancel : y^j*z^j=1 := by dsimp [z]; rw [← mul_pow,mul_inv_cancel₀ y0.ne',one_pow]
  have mul := mul_le_mul_of_nonneg_left final (pow_pos y0 j).le
  rw [mul_left_comm,cancel,mul_one] at mul
  simpa [initialSum,z,div_eq_mul_inv] using mul

theorem logGrowth {z : ℝ} (hz : 0≤z) (hz1 : z≤1) : z/2 ≤ log (1+z) := by
  have h : 0<1+z := by linarith
  have inv := log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [log_inv] at inv
  have lower : z/(1+z)≤log (1+z) := by
    have e : z/(1+z)=1-(1+z)⁻¹ := by field_simp; ring
    linarith
  exact (by rw [div_le_div_iff₀ (by norm_num : 0<(2:ℝ)) h]; nlinarith [mul_nonneg hz (sub_nonneg.mpr hz1)] : z/2≤z/(1+z)).trans lower

end MatchingBinomialBudget
