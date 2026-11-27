import ClosureSystems.WitnessVarianceTail

/-! # Uniform square-root-band coefficients for the stopped witness estimate

All inequalities here are finite. For m≥1024 the degree-16 binomial tail
dominates m⁶ when the remaining ground has linear size. A restart probability
at most one half, at most m² exceptions and L²≤m then suffice for O(1/m).
-/
open Finset WitnessVarianceTail
open scoped Nat
namespace VarianceBandConstants

theorem tail {m H : ℕ} (hm : 1024 ≤ m) (room : m ≤ 8*(m-H+1-16)) :
    m^6 ≤ (m-H).choose 16 := by
  have hc : 8^16*(16)! ≤ m^10 := by
    apply le_trans (b := 1024^10) _ (Nat.pow_le_pow_left hm 10)
    decide
  have hn := Nat.pow_le_pow_left room 16
  rw [mul_pow] at hn
  have hd := Nat.pow_sub_le_descFactorial (m-H) 16
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hd
  have h : (8^16*(16)!)*m^6 ≤ (8^16*(16)!)*(m-H).choose 16 := calc
    _ ≤ m^10*m^6 := Nat.mul_le_mul_right _ hc
    _ = m^16 := by rw [← pow_add]
    _ ≤ _ := hn
    _ ≤ 8^16*((16)!*(m-H).choose 16) := Nat.mul_le_mul_left _ hd
    _ = _ := by ac_rfl
  exact Nat.le_of_mul_le_mul_left h (by positivity)

lemma normalized {m q L F D s : ℝ} (hm : 1 ≤ m) (hq : m ≤ 8*q) (hl : L^2 ≤ m)
    (hf : F ≤ m^2) (hd : m^6 ≤ D) (hs : (1:ℝ)/2 ≤ s) :
    let p₁ := 2*m/q/s + m*F/D
    let p₂ := 4*m/q^2/s + m*(2*F)/D
    let p₄ := 4*m*(2*L)^2/q^4/s + m*(4*F)/D
    1/s * (2/q) * p₁ + 3*p₂ + m*p₄ ≤ 135000/m := by
  dsimp only
  have hm0 : 0 < m := by linarith
  have hq0 : 0 < q := by linarith
  have hs0 : 0 < s := by linarith
  have hd0 : 0 < D := (pow_pos hm0 6).trans_le hd
  have hshift : m^3 ≤ m^6 := by exact pow_le_pow_right₀ hm (by decide)
  have hshift4 : m^4 ≤ m^6 := by exact pow_le_pow_right₀ hm (by decide)
  have hshift5 : m^5 ≤ m^6 := by exact pow_le_pow_right₀ hm (by decide)
  have ret : 1/s ≤ 2 := (div_le_iff₀ hs0).mpr (by linarith)
  have den : 2/q ≤ 16/m := (div_le_div_iff₀ hq0 hm0).mpr (by linarith)
  have one : 2*m/q/s + m*F/D ≤ 33 := by
    have ha : 2*m/q/s ≤ 32 := (div_le_iff₀ hs0).mpr (by
      have : 2*m/q ≤ 16 := (div_le_iff₀ hq0).mpr (by linarith)
      linarith)
    have hb : m*F/D ≤ 1 := (div_le_iff₀ hd0).mpr (by nlinarith [mul_le_mul_of_nonneg_left hf hm0.le])
    linarith
  have two : 4*m/q^2/s + m*(2*F)/D ≤ 514/m := by
    have hq2 := pow_le_pow_left₀ hm0.le hq 2
    have ha : 4*m/q^2/s ≤ 512/m := by
      rw [div_div, div_le_div_iff₀ (mul_pos (sq_pos_of_pos hq0) hs0) hm0]
      nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg q)]
    have hb : m*(2*F)/D ≤ 2/m := (div_le_div_iff₀ hd0 hm0).mpr (by
      nlinarith [mul_le_mul_of_nonneg_left hf (sq_nonneg m)])
    linarith [add_le_add ha hb, show 512/m+2/m=514/m by ring]
  have four : 4*m*(2*L)^2/q^4/s + m*(4*F)/D ≤ 131076/m^2 := by
    have hq4 := pow_le_pow_left₀ hm0.le hq 4
    have ha : 4*m*(2*L)^2/q^4/s ≤ 131072/m^2 := by
      rw [div_div, div_le_div_iff₀ (mul_pos (pow_pos hq0 4) hs0) (sq_pos_of_pos hm0)]
      nlinarith [mul_le_mul_of_nonneg_left hs (pow_nonneg hq0.le 4),
        mul_le_mul_of_nonneg_left hl (pow_nonneg hm0.le 3)]
    have hb : m*(4*F)/D ≤ 4/m^2 := (div_le_div_iff₀ hd0 (sq_pos_of_pos hm0)).mpr (by
      nlinarith [mul_le_mul_of_nonneg_left hf (pow_nonneg hm0.le 3)])
    linarith [add_le_add ha hb, show 131072/m^2+4/m^2=131076/m^2 by ring]
  have a := mul_le_mul_of_nonneg_right (mul_le_mul ret den (by positivity) (by norm_num)) (by norm_num : (0:ℝ) ≤ 33)
  have b := mul_le_mul_of_nonneg_left one (show 0 ≤ 1/s*(2/q) by positivity)
  have c := mul_le_mul_of_nonneg_left four hm0.le
  have e : m*(131076/m^2) = 131076/m := by field_simp
  rw [e] at c
  calc
    _ ≤ 2*(16/m)*33 + 3*(514/m) + 131076/m :=
      add_le_add (add_le_add (b.trans a) (mul_le_mul_of_nonneg_left two (by norm_num))) c
    _ = 133674/m := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (by norm_num) hm0.le

end VarianceBandConstants
