import ClosureSystems.PolynomialWindowScales

/-! Check every finite scale hypothesis at the root-based choice. -/
open Real AdjacentWindowScale PolynomialWindowScales
namespace PolynomialWindowValid

theorem valid {B n k : ℕ} (b : 1 ≤ B) (large : (threshold B)^100 ≤ n)
    (mid : n ≤ 3*(k+2)) (right : k+2 ≤ n) : (design B n k).Valid := by
  let z := root n
  let s := width B z
  have a : Bounds B n z := bounds B n large
  obtain ⟨s2,su,small⟩ := width_props a b mid
  change 2 ≤ s at s2; change s ≤ z^3 at su; change 2*s^2 ≤ k+2 at small
  have zl := a.zlo
  have sl : s ≤ k+2 := by nlinarith
  have sj : s-1+1=s := by omega
  have zd : (1:ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
  have sd : (0:ℝ)<s := by exact_mod_cast (show 0<s by omega)
  have nd : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have br : (1:ℝ) ≤ B := by exact_mod_cast b
  have rz : ((k+2:ℕ):ℝ) ≤ n := by exact_mod_cast right
  have mr : (n:ℝ) ≤ 3*((k+2:ℕ):ℝ) := by exact_mod_cast mid
  have zm : (s:ℝ) ≤ (z:ℝ)^3 := by exact_mod_cast su
  have zbig : 100000*((B:ℝ)+1)^2 ≤ z := by exact_mod_cast a.large
  have largeB : 2424*(1+(B:ℝ)) ≤ z := by nlinarith
  have four : (404:ℝ) ≤ z := by linarith
  have high : (n:ℝ) ≤ (z:ℝ)^101 := by exact_mod_cast a.upper
  have sform : (s:ℝ)=32*(B:ℝ)*(z:ℝ)^2 := by simp [s,width]
  have l2 : 1/2 ≤ log (2:ℝ) := by linarith [Real.log_two_gt_d9]
  have lp := a.logs
  have lnon : 0 ≤ log (n:ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have poly (i j : ℕ) (h : i ≤ j) : (z:ℝ)^i ≤ (z:ℝ)^j := pow_le_pow_right₀ zd h
  have samp : 4*(n:ℝ)*log n ≤ (z:ℝ)^24*(z:ℝ)^80 := calc
    _ ≤ 4*((z:ℝ)^101)*(101*z) := by gcongr
    _ = 404*(z:ℝ)^102 := by ring
    _ ≤ (z:ℝ)*(z:ℝ)^102 := by gcongr
    _ = (z:ℝ)^103 := by ring
    _ ≤ (z:ℝ)^104 := poly _ _ (by decide)
    _ = _ := by ring
  have mix : 24*(1+(B:ℝ))*(s:ℝ)^4*log n ≤ (z:ℝ)^80 := calc
    _ ≤ 24*(1+(B:ℝ))*((z:ℝ)^3)^4*(101*z) := by gcongr
    _ = (2424*(1+(B:ℝ)))*(z:ℝ)^13 := by ring
    _ ≤ (z:ℝ)*(z:ℝ)^13 := by gcongr
    _ = (z:ℝ)^14 := by ring
    _ ≤ _ := poly _ _ (by decide)
  have half : 12*(1+(B:ℝ))*(s:ℝ)^4*log n ≤ (z:ℝ)^80*log 2 := by
    have h := mul_le_mul_of_nonneg_left l2 (show (0:ℝ) ≤ (z:ℝ)^80 by positivity)
    linarith only [h,mix]
  unfold Design.Valid
  change 2 ≤ n ∧ k+2-s+(s-1)=k+1 ∧ 1 ≤ z^2 ∧ 0<z^80 ∧ 0<1/((n:ℝ)*s) ∧
    0 ≤ (B:ℝ)/n ∧ 1 ≤ (B:ℝ) ∧ ((k+2:ℕ):ℝ)*((B:ℝ)/n) ≤ B ∧ 0 ≤ 1/(s:ℝ) ∧
    1/(s:ℝ) ≤ 1 ∧ 2*(s-1+1)^2 ≤ k+2 ∧
    (((k+2:ℕ):ℝ)/((s-1+1:ℕ):ℝ))*((B:ℝ)/n)*(z^2:ℕ)+(1/(s:ℝ))*B ≤ 1/4 ∧
    4*(n:ℝ)*log n ≤ (z^24:ℕ)*(z^80:ℕ) ∧
    (1+(B:ℝ))*(2*log n/(z^80:ℕ))*(2*((s-1+1:ℕ):ℝ)) ≤ ((((k+2:ℕ):ℝ)/((s-1+1:ℕ):ℝ))*(1/((n:ℝ)*s)))*((1/(s:ℝ))*log 2)
  rw [sj]; push_cast
  refine ⟨by omega,by omega,by nlinarith,by positivity,by positivity,by positivity,br,?_,by positivity,?_,small,?_,samp,?_⟩
  · rw [← mul_div_assoc,div_le_iff₀ nd]; push_cast at rz; nlinarith only [mul_le_mul_of_nonneg_right rz (show (0:ℝ) ≤ B by positivity)]
  · apply (div_le_iff₀ sd).mpr; exact_mod_cast (show 1 ≤ 1*s by omega)
  · have u : (k+2:ℝ)/s*(B/n)*(z:ℝ)^2 ≤ (B*(z:ℝ)^2)/s := by
      field_simp [sd.ne',nd.ne']; push_cast at rz; exact rz
    have h : ((B:ℝ)*(z:ℝ)^2)/s+1/(s:ℝ)*B ≤ 1/4 := by
      field_simp [sd.ne']; rw [sform]; nlinarith [mul_le_mul_of_nonneg_left (poly 0 2 (by decide)) (show (0:ℝ) ≤ B by positivity)]
    linarith only [u,h]
  · have h := mul_le_mul_of_nonneg_right mr (show (0:ℝ) ≤ 4*(1+B)*(s:ℝ)^4*log n by positivity)
    have h' := mul_le_mul_of_nonneg_left half (show (0:ℝ) ≤ (k+2:ℕ) by positivity)
    field_simp [sd.ne',nd.ne',(by positivity : (z:ℝ)≠0)]
    push_cast at h h'
    nlinarith only [h,h']

end PolynomialWindowValid
