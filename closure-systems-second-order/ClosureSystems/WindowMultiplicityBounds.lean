import ClosureSystems.AdjacentWindowScale

/-! The two fixed expenses of an adjacent row use the number of windows
and the number of possible common cores. These bounds are uniform over the
middle third and retain the square of the ground size in the denominator. -/
open Nat
namespace WindowMultiplicityBounds

theorem window {n r l : ℕ} (lr : l+2≤r) (rn : r≤n) (away : n≤3*(n-r)) :
    n^2*n.choose l≤18*(r.choose l)*n.choose (n/2) := by
  let a := n-r
  have rel : n-l=a+(r-l) := by dsimp [a]; omega
  have sym : (n-l).choose (r-l)=(n-l).choose a := by
    rw [← Nat.choose_symm (show r-l≤n-l by omega)]
    congr 1; omega
  have o : (a+2).choose a=(a+2).choose 2 := by
    rw [← Nat.choose_symm (show 2≤a+2 by omega),Nat.add_sub_cancel]
  have mono := Nat.choose_le_choose a (show a+2≤n-l by omega)
  rw [o, ← sym] at mono
  have h := Nat.choose_succ_right_eq (a+2) 1
  simp only [Nat.choose_one_right,show a+2-1=a+1 by omega] at h
  have na : n≤3*a := away
  have ns := Nat.pow_le_pow_left na 2
  have factor : n^2 ≤ 18*(n-l).choose (r-l) := by nlinarith
  have eq := Nat.choose_mul (n:=n) (k:=r) (s:=l) (by omega)
  calc
    _ ≤ 18*(n-l).choose (r-l)*n.choose l := Nat.mul_le_mul_right _ factor
    _ = 18*r.choose l*n.choose r := by rw [show 18*(n-l).choose (r-l)*n.choose l=18*(n.choose l*(n-l).choose (r-l)) by ring,← eq]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.choose_le_middle r n)

theorem core {n k l j : ℕ} (hr : l+j=k+1) (middle : n≤3*(k+1)) :
    n^2*k.choose l ≤ 9*((k+2).choose l)*(j+1)^2 := by
  have a := Nat.choose_mul_succ_eq k l
  have b := Nat.choose_mul_succ_eq (k+1) l
  rw [show k+1-l=j by omega] at a
  rw [show k+1+1-l=j+1 by omega] at b
  have ns := Nat.pow_le_pow_left middle 2
  have le : n^2≤9*((k+1)*(k+2)) := by nlinarith
  calc
    _ ≤ 9*((k+1)*(k+2))*k.choose l := Nat.mul_le_mul_right _ le
    _ = 9*((k+2).choose l)*(j*(j+1)) := by
      calc
        _ = 9*((k.choose l*(k+1))*(k+2)) := by ring
        _ = 9*(((k+1).choose l*(k+2))*j) := by rw [a]; ring
        _ = _ := by rw [b]; ring
    _ ≤ _ := by gcongr <;> nlinarith

end WindowMultiplicityBounds
