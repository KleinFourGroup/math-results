import ClosureSystems.BinomRatio
import ClosureSystems.VarianceSourceSum

/-! The probability of an individual source visit in the square-root band
is uniformly at most exp(8) divided by the central binomial coefficient. -/
open Finset ChainModel StoppedDyadCharge AcquiredPointLift
open scoped Classical Nat
namespace BandSiteMass

theorem compare {k L : ℕ} (hk : 0 < k) (room : 2*L ≤ k) (sq : L^2 ≤ 2*k)
    {h : ℕ} (hh : h ≤ L) :
    ((2*k).choose k:ℝ) ≤ Real.exp 8 * ((2*k).choose (k+h):ℝ) := by
  have kp : (0:ℝ) < k := by exact_mod_cast hk
  have step {i : ℕ} (hi : i < L) :
      ((2*k).choose (k+i):ℝ) ≤ Real.exp (4*(L:ℝ)/k)*((2*k).choose (k+(i+1)):ℝ) := by
    have rel := Nat.choose_succ_right_eq (2*k) (k+i)
    rw [show 2*k-(k+i)=k-i by omega] at rel
    have r : ((2*k).choose (k+(i+1)):ℝ)*((k:ℝ)+i+1) =
        ((2*k).choose (k+i):ℝ)*((k:ℝ)-i) := by
      rw [← Nat.cast_sub (by omega : i ≤ k)]; exact_mod_cast rel
    have pm : 0 < (k:ℝ)-i := sub_pos.mpr (by exact_mod_cast (show i < k by omega))
    have size : (2:ℝ)*L ≤ k := by exact_mod_cast room
    have il : (i:ℝ)+1 ≤ L := by exact_mod_cast hi
    have coeff : (k:ℝ)+i+1 ≤ (4*(L:ℝ)/k+1)*((k:ℝ)-i) := by
      field_simp
      nlinarith [mul_nonneg (show 0 ≤ (L:ℝ) by positivity) (show 0 ≤ (k:ℝ)-2*i by linarith),
        mul_nonneg (show 0 ≤ 2*(L:ℝ)-(2*i+1) by linarith) kp.le]
    have e := Real.add_one_le_exp (4*(L:ℝ)/k)
    apply le_of_mul_le_mul_right _ pm
    rw [← r,mul_assoc]
    calc
      _ ≤ ((2*k).choose (k+(i+1)):ℝ)*(Real.exp (4*(L:ℝ)/k)*((k:ℝ)-i)) :=
        mul_le_mul_of_nonneg_left (coeff.trans (mul_le_mul_of_nonneg_right e pm.le)) (by positivity)
      _ = _ := by ring
  have all (i : ℕ) (hi : i ≤ L) :
      ((2*k).choose k:ℝ) ≤ Real.exp (4*(L:ℝ)*i/k)*((2*k).choose (k+i):ℝ) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have bd := mul_le_mul_of_nonneg_left (step (show i < L by omega)) (Real.exp_nonneg (4*(L:ℝ)*i/k))
      apply (ih (by omega)).trans
      apply bd.trans_eq
      rw [← mul_assoc,← Real.exp_add]
      push_cast
      congr 2
      ring
  apply (all h hh).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply Real.exp_le_exp.mpr
  rw [div_le_iff₀ kp]
  have L2 : (L:ℝ)^2 ≤ 2*k := by exact_mod_cast sq
  nlinarith [mul_le_mul_of_nonneg_left (show (h:ℝ) ≤ L by exact_mod_cast hh) (Nat.cast_nonneg (α := ℝ) L)]

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem visit (u : Finset α) {k L : ℕ} (even : Fintype.card α=2*k) (hk : 0<k)
    (room : 2*L ≤ k) (sq : L^2 ≤ 2*k) (lo : k≤#u) (hi : #u≤k+L) :
    count (fun τ => pre τ #u=u) / ((Fintype.card α).factorial:ℝ) ≤
      Real.exp 8 / ((2*k).choose k:ℝ) := by
  have eq : count (fun τ => pre τ #u=u)*((Fintype.card α).choose #u:ℝ) =
      ((Fintype.card α).factorial:ℝ) := by
    unfold count
    rw [level_count rfl]
    have n := Nat.choose_mul_factorial_mul_factorial (card_le_univ u)
    exact_mod_cast (show _ * _ * (Fintype.card α).choose #u = _ from by
      simpa only [mul_comm,mul_assoc,mul_left_comm] using n)
  have hm : (0:ℝ)<((Fintype.card α).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  have cen : (0:ℝ)<((2*k).choose k:ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have c := compare hk room sq (h := #u-k) (by omega)
  rw [show k+(#u-k)=#u by omega,← even] at c
  rw [div_le_div_iff₀ hm cen,← eq]
  rw [even] at *
  nlinarith [mul_le_mul_of_nonneg_left c (show 0 ≤ count (fun τ => pre τ #u=u) by unfold count; positivity)]

end BandSiteMass
