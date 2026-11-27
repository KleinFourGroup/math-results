import ClosureSystems.ShortGapStars
import ClosureSystems.SingletonEvents

/-! The short and cleanup prices on the actual square-root band. If j =
0,1,2,3 the cleanup coefficients have orders 1/m, L/m², L²/m³, L³/m⁴.
At short distances the reciprocal binomial factors have orders m⁻¹ through
m⁻⁴. The last price can be multiplied by the full distant list size. -/
open Finset StoppedDyadCharge
open scoped Nat
namespace GapPriceConstants

lemma room {m k L a j : ℕ} (even : m = 2*k) (hm : 1024 ≤ m) (sq : L^2 ≤ m)
    (ha : a ≤ k+L) (hj : j ≤ 5) : m ≤ 8*(m-a+1-j) := by
  have small : 32*L ≤ m := by
    by_cases h : 32 ≤ L
    · nlinarith [Nat.mul_le_mul_right L h]
    · omega
  omega

lemma falling {m k L a j : ℕ} (even : m = 2*k) (hm : 1024 ≤ m) (sq : L^2 ≤ m)
    (ha : a ≤ k+L) (hj : j ≤ 5) : (m:ℝ)^j ≤ (8:ℝ)^j * ((m-a).descFactorial j:ℝ) := by
  have low := Nat.pow_le_pow_left (room even hm sq ha hj) j
  rw [mul_pow] at low
  exact_mod_cast low.trans (Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial _ _))

theorem cleanup {m k L a j : ℕ} (even : m = 2*k) (hm : 1024 ≤ m) (sq : L^2 ≤ m)
    (ha : a ≤ k+L) (hj : j ≤ 3) :
    cap m a L 2 j/(1-(1/2:ℝ)) ≤ 
      (512:ℝ)*16^j*(L:ℝ)^j/(m:ℝ)^(1+j) := by
  have mpos : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have den := falling (a := a) (j := 2+j) even hm sq ha (by omega)
  have dpos : (0:ℝ)<((m-a).descFactorial (2+j):ℝ) := by
    by_contra! no
    have := mul_nonpos_of_nonneg_of_nonpos (by positivity : (0:ℝ) ≤ 8^(2+j)) no
    linarith [pow_pos mpos (2+j)]
  unfold cap
  norm_num
  rw [div_div_eq_mul_div,div_one,div_mul_eq_mul_div,div_le_div_iff₀ dpos (pow_pos mpos _)]
  have h := mul_le_mul_of_nonneg_right den (show 0 ≤ (8:ℝ)*(2*(L:ℝ))^j by positivity)
  calc
    _ = (m:ℝ)^(2+j)*(8*(2*(L:ℝ))^j) := by rw [pow_add,pow_add]; ring
    _ ≤ _ := h
    _ = _ := by rw [pow_add,mul_pow,show (16:ℝ)=8*2 by norm_num,mul_pow]; ring

theorem short {m k L a t : ℕ} (even : m = 2*k) (hm : 1024 ≤ m) (sq : L^2 ≤ m)
    (ht : t ≤ k+L) (half : 2*(k+L-a) ≤ m-a) {j : ℕ} (hj : j ≤ 4) (gap : a+j ≤ t) :
    (1:ℝ)/((m-a).choose (t-a):ℝ) ≤ (j.factorial:ℝ)*8^j/(m:ℝ)^j := by
  have den := falling (a := k+L) (j := j) even hm sq le_rfl (by omega)
  have choose := StoppedExceptions.choose_tail (m := m) gap ht half
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul] at den
  have mpos : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have htground : t ≤ m := by
    have r := room (a := k+L) (j := 5) even hm sq le_rfl (by decide); omega
  have pos : (0:ℝ)<((m-a).choose (t-a):ℝ) := by exact_mod_cast Nat.choose_pos (Nat.sub_le_sub_right htground _)
  rw [div_le_div_iff₀ pos (pow_pos mpos _),one_mul]
  apply den.trans
  rw [← mul_assoc,mul_comm ((8:ℝ)^j)]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast choose) (by positivity)

end GapPriceConstants
