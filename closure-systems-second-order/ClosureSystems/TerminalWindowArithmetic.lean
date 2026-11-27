import ClosureSystems.PolynomialWindowScales

/-! Dimensions and thresholds for a square-root block of terminal
degree bounded by n times the twentieth power of its integer hundredth
root. This exceeds n log n and leaves room in both distant estimates. -/
open Real PolynomialWindowScales Finset
namespace TerminalWindowArithmetic
def degree (n : ℕ) := n*(root n)^20
def rows (k L : ℕ) := Icc (k-2) (k+L-2)

theorem band {n k L : ℕ} (even : n=2*k) (big : 1024 ≤ n) (sq : L^2 ≤ n) :
    (∀ i∈rows k L,n ≤ 3*(i+1) ∧ n ≤ 3*(n-(i+2)) ∧ i+2 ≤ n) ∧
    (∀ j,k ≤ j → j ≤ k+L → j∈(rows k L).image (fun i => i+2)) ∧ #(rows k L)=L+1 := by
  have l : 6*L ≤ n := by by_cases h : L ≤ 6 <;> nlinarith
  refine ⟨?_,?_,?_⟩
  · intro i hi; obtain ⟨a,b⟩ := mem_Icc.mp hi; omega
  · intro j a b; exact mem_image.mpr ⟨j-2,mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
  · simp [rows,Nat.card_Icc]; omega

theorem scale {B n L F : ℕ} (large : (threshold B)^100 ≤ n) (sq : L^2 ≤ n) (small : F ≤ degree n) :
    256*F ≤ n^2 ∧ F*L^3 ≤ n^3 ∧ 4*B*F*L ≤ n^2 ∧
    (L:ℝ)*logb 2 ((n:ℝ)+1) ≤ n ∧ (L:ℝ)+1 ≤ 2*sqrt n := by
  let z := root n
  have a : Bounds B n z := bounds B n large
  have zl := a.zlo; have zbig := a.large
  have low := a.lower
  have p (i j : ℕ) (h : i ≤ j) : z^i ≤ z^j := Nat.pow_le_pow_right (by omega) h
  have lb : 4*B ≤ z := by nlinarith
  have lc : 256 ≤ z := by nlinarith
  have fr : F ≤ n*z^20 := small
  have thr : 256*z^20 ≤ n := calc
    _ ≤ z*z^20 := Nat.mul_le_mul_right _ lc
    _ = z^21 := by ring
    _ ≤ n := (p 21 100 (by decide)).trans low
  have rootle : (z:ℝ)^50 ≤ sqrt n := by
    rw [Real.le_sqrt (by positivity) (by positivity)]; convert (show (z:ℝ)^100 ≤ n by exact_mod_cast low) using 1 <;> ring
  have Lsq : (L:ℝ) ≤ sqrt n := by rw [Real.le_sqrt (by positivity) (by positivity)]; exact_mod_cast sq
  have sqn := sq_sqrt (show (0:ℝ) ≤ n by positivity)
  have power : z^50*L ≤ n := by
    have realBound : (z:ℝ)^50*(L:ℝ) ≤ (n:ℝ) :=
      (mul_le_mul rootle Lsq (Nat.cast_nonneg _) (sqrt_nonneg _)).trans_eq (by nlinarith only [sqn])
    exact_mod_cast realBound
  have z20 : z^20*L ≤ n := (Nat.mul_le_mul_right _ (p 20 50 (by decide))).trans power
  have z21 : z^21*L ≤ n := (Nat.mul_le_mul_right _ (p 21 50 (by decide))).trans power
  have zn : z ≤ n := by simpa using (p 1 100 (by decide)).trans low
  have npos : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have root1 : 1 ≤ sqrt (n:ℝ) := by rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast (show 1^2 ≤ n by omega)
  refine ⟨?_,?_,?_,?_,by linarith only [Lsq,root1]⟩
  · calc
      _ ≤ 256*(n*z^20) := Nat.mul_le_mul_left _ fr
      _ = n*(256*z^20) := by ring
      _ ≤ n*n := Nat.mul_le_mul_left _ thr
      _ = _ := by ring
  · calc
      _ ≤ (n*z^20)*L^3 := Nat.mul_le_mul_right _ fr
      _ = n*((z^20*L)*L^2) := by ring
      _ ≤ n*(n*n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul z20 sq)
      _ = _ := by ring
  · calc
      _ ≤ 4*B*(n*z^20)*L := by gcongr
      _ = n*((4*B)*z^20*L) := by ring
      _ ≤ n*(z*z^20*L) := by gcongr
      _ = n*(z^21*L) := by ring
      _ ≤ n*n := Nat.mul_le_mul_left _ z21
      _ = _ := by ring
  · have l2 : 1/2 ≤ log (2:ℝ) := by linarith [Real.log_two_gt_d9]
    have up := Real.log_le_log (show (0:ℝ)<(n:ℝ)+1 by positivity) (show (n:ℝ)+1 ≤ 2*n by
      have h : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      linarith)
    rw [Real.log_mul (by norm_num) npos.ne'] at up
    have zr : (256:ℝ) ≤ z := by exact_mod_cast lc
    have a1 := a.logs
    have b : logb 2 ((n:ℝ)+1) ≤ (z:ℝ)^2 := by
      unfold logb; apply (div_le_iff₀ (by positivity)).mpr
      nlinarith only [up,a1,Real.log_two_lt_d9,mul_le_mul_of_nonneg_left l2 (sq_nonneg (z:ℝ)),
        mul_le_mul_of_nonneg_right zr (Nat.cast_nonneg z),zr]
    have b' : logb 2 ((n:ℝ)+1) ≤ sqrt n := b.trans ((show (z:ℝ)^2 ≤ (z:ℝ)^50 by exact_mod_cast p 2 50 (by decide)).trans rootle)
    have out := mul_le_mul_of_nonneg_left b' (Nat.cast_nonneg L)
    exact out.trans ((mul_le_mul_of_nonneg_right Lsq (sqrt_nonneg _)).trans_eq (by nlinarith only [sqn]))
end TerminalWindowArithmetic
