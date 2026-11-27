import ClosureSystems.SplitEntropy

/-! A bit with a deterministic allowance c between half and all of
its weight v can charge the residual cost to its selected mass. -/
open Real SplitEntropy
namespace SmallLeafBit

lemma unbalanced {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    bit a b ≤ ((a+b)/2+2*b)*log 2 := by
  have h := bit_le_cross (p := 3/4) (q := 1/4) ha hb (by norm_num) (by norm_num) (by norm_num)
  have half : -log (3/4) ≤ log 2/2 := by
    have cl := log_le_log (by norm_num : (0:ℝ)<(4/3:ℝ)^2) (by norm_num : (4/3:ℝ)^2≤2)
    rw [log_pow,show (4/3:ℝ)=(3/4)⁻¹ by norm_num,log_inv] at cl
    norm_num at cl; linarith
  have quarter : -log (1/4)=2*log 2 := by
    rw [one_div,log_inv,neg_neg,show (4:ℝ)=2^2 by norm_num,log_pow]; norm_num
  have fee := mul_le_mul_of_nonneg_left half ha
  have bq := congrArg (fun t : ℝ => b*t) quarter
  have pos : 0≤b*log 2 := mul_nonneg hb (log_nonneg (by norm_num))
  linarith only [h,fee,bq,pos]

theorem allowance {a b v c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hv : 0 ≤ v) (lo : v/2 ≤ c) (hi : c ≤ v) :
    v*bit a b ≤ (c*(a+b)+4*(v-c)*b)*log 2 := by
  have ln2 : 0≤log 2 := log_nonneg (by norm_num)
  by_cases p : a+b ≤ 4*b
  · apply (mul_le_mul_of_nonneg_left (bit_le_log_two ha hb) hv).trans
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ ln2
    nlinarith [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr p)]
  · apply (mul_le_mul_of_nonneg_left (unbalanced ha hb) hv).trans
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ ln2
    nlinarith [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr (le_of_not_ge p))]

end SmallLeafBit
