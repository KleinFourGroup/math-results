import ClosureSystems.AdjacentWindowScale

/-! An explicit window design for every sufficiently large dimension.
The integer hundredth root makes both the sample size and the core
overhead polynomial, while all row-dependent constants are fixed. -/
open Real AdjacentWindowScale
namespace PolynomialWindowScales
def root (n : ℕ) := Nat.nthRoot 100 n
def width (B z : ℕ) := 32*B*z^2
def threshold (B : ℕ) := 2^100+100000*(B+1)^2
noncomputable def design (B n k : ℕ) : Design n k :=
  let z := root n
  let s := width B z
  ⟨k+2-s,s-1,z^2,z^80,z^24,(B:ℝ)/n,1/((n:ℝ)*s),B,1/(s:ℝ)⟩

structure Bounds (B n z : ℕ) : Prop where
  large : 100000*(B+1)^2 ≤ z
  zlo : 2 ≤ z
  lower : z^100 ≤ n
  upper : n ≤ z^101
  logs : log n ≤ 101*(z:ℝ)

lemma bounds (B n : ℕ) (h : (threshold B)^100≤n) : Bounds B n (root n) := by
  let z := root n
  have hz : threshold B≤z := (Nat.le_nthRoot_iff (by decide : 100≠0)).mpr h
  have l : 100000*(B+1)^2≤z := by dsimp [threshold] at hz; omega
  have z2 : 2≤z := by dsimp [threshold] at hz; omega
  have c : 2^100≤z := by dsimp [threshold] at hz; omega
  have lpow : z^100≤n := Nat.pow_nthRoot_le (.inl (by decide))
  have hnext : n<(z+1)^100 := Nat.lt_pow_nthRoot_add_one (by decide) n
  have up : n≤z^101 := calc
    n ≤ (z+1)^100 := hnext.le
    _ ≤ (2*z)^100 := by gcongr <;> omega
    _ = 2^100*z^100 := mul_pow _ _ _
    _ ≤ z*z^100 := Nat.mul_le_mul_right _ c
    _ = _ := by ring
  have nz : 0<n := lt_of_lt_of_le (pow_pos (by omega) _) lpow
  have zr : 0<(z:ℝ) := by exact_mod_cast (show 0<z by omega)
  have lp := Real.log_le_log (by exact_mod_cast nz : 0<(n:ℝ))
    (by exact_mod_cast up : (n:ℝ)≤(z:ℝ)^101)
  rw [Real.log_pow] at lp
  refine ⟨l,z2,lpow,up,?_⟩
  change log (n:ℝ)≤101*(z:ℝ); norm_num at lp; linarith [Real.log_le_sub_one_of_pos zr]

lemma width_props {B n z k : ℕ} (a : Bounds B n z) (b : 1≤B) (mid : n≤3*(k+2)) :
    2≤width B z ∧ width B z≤z^3 ∧ 2*(width B z)^2≤k+2 := by
  have large := a.large
  have sm : 32*B ≤ z := by nlinarith
  have zl := a.zlo
  have s2 : 2≤width B z := by unfold width; nlinarith [Nat.one_le_pow 2 z (by omega)]
  have su : width B z≤z^3 := by
    unfold width; calc
      _ ≤ z*z^2 := Nat.mul_le_mul_right _ sm
      _ = _ := by ring
  have z6 : 6≤z^3 := by nlinarith [Nat.pow_le_pow_left zl 3]
  have p : z^9≤z^100 := Nat.pow_le_pow_right (by omega) (by decide)
  have sq := Nat.pow_le_pow_left su 2
  have m : 6*(width B z)^2≤n := calc
    _ ≤ z^3*(z^3)^2 := Nat.mul_le_mul z6 sq
    _ = z^9 := by ring
    _ ≤ n := p.trans a.lower
  exact ⟨s2,su,by omega⟩

end PolynomialWindowScales
