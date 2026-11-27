import ClosureSystems.SharpFilledPool

/-! Sum the row, star and name allowances at the true block width. The
terminal pool-size bound is explicit, so only the middle layer occurs
in the final constant. -/
open Real FilledAdjacentCharge PolynomialWindowScales
namespace TerminalEntropyError
noncomputable def factor (B : ℕ) : ℝ := 16*(B:ℝ)+428*(1+(B:ℝ))*SharpAdjacentRows.constant B

theorem bound {n p u L B : ℕ} {K : ℝ} (np : 0<n) (kp : 0 ≤ K) (size : (p:ℝ) ≤ 4*K)
    (rows : (u:ℝ) ≤ 2*sqrt n) (middle : (n.choose (n/2):ℝ)=K)
    (ln : (L:ℝ)*logb 2 ((n:ℝ)+1) ≤ n) :
    (p:ℝ)*(((B:ℝ)*L/(n:ℝ)^2)*logb 2 ((n:ℝ)+1)+3*(B:ℝ)/n)+
    (perSite B n*(2*p)+(u:ℝ)*perRow B n)/log 2 ≤ factor B*K/n := by
  let V := (1+(B:ℝ))*SharpAdjacentRows.constant B
  have vp : 0 ≤ V := by unfold V SharpAdjacentRows.constant; positivity
  have nr : (0:ℝ)<n := by exact_mod_cast np
  have sr := sqrt_pos.mpr nr
  have l2 : 1/2 ≤ log (2:ℝ) := by linarith [Real.log_two_gt_d9]
  have nlog : ((B:ℝ)*L/(n:ℝ)^2)*logb 2 ((n:ℝ)+1) ≤ B/n := by
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) nr]
    have h := mul_le_mul_of_nonneg_left ln (show (0:ℝ) ≤ B*n by positivity)
    linarith only [h]
  have name : (p:ℝ)*(((B:ℝ)*L/(n:ℝ)^2)*logb 2 ((n:ℝ)+1)+3*(B:ℝ)/n) ≤ 16*(B:ℝ)*K/n := calc
    _ ≤ (p:ℝ)*(4*B/n) := by gcongr; simp only [div_eq_mul_inv] at nlog ⊢; linarith only [nlog]
    _ ≤ (4*K)*(4*B/n) := mul_le_mul_of_nonneg_right size (by positivity)
    _ = _ := by ring
  have ef : perSite B n=20*V/n := by unfold perSite V; ring
  have er : perRow B n=27*V*K/((n:ℝ)*sqrt n) := by unfold perRow V; rw [middle]; ring
  have one : perSite B n*(2*p) ≤ 160*V*K/n := by
    rw [ef]; have h := mul_le_mul_of_nonneg_left size (show 0 ≤ 40*V/n by positivity); simp only [div_eq_mul_inv] at h ⊢; linarith only [h]
  have two : (u:ℝ)*perRow B n ≤ 54*V*K/n := by
    rw [er]; apply le_trans (mul_le_mul_of_nonneg_right rows (by positivity))
    apply le_of_eq; field_simp; ring
  have term : (perSite B n*(2*p)+(u:ℝ)*perRow B n)/log 2 ≤ 428*V*K/n := by
    apply (div_le_iff₀ (by positivity)).mpr
    have h := mul_le_mul_of_nonneg_left l2 (show 0 ≤ 428*V*K/n by positivity)
    simp only [div_eq_mul_inv] at one two h ⊢; linarith only [one,two,h]
  unfold factor; dsimp only [V] at term; simp only [div_eq_mul_inv] at name term ⊢; linarith only [name,term]
end TerminalEntropyError
