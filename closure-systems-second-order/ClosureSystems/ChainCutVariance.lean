import Mathlib

/-!
# Random-cut variance from upper-shadow growth

For a local antichain in a Boolean lattice, `f j` is the probability of having
hit by rank `j`, `u j` is the level density of the upward closure, and `miss`
is the probability of never hitting. The excess `u-f` increases with shadow growth.
The combinatorial shadow estimate is an explicit hypothesis below.
-/

open Finset

namespace ChainCutVariance

private theorem sum_increments (g : ℕ → ℝ) (R : ℕ) :
    ∑ j ∈ range R, (g (j+1) - g j) = g R - g 0 := by
  induction R with
  | zero => simp
  | succ R ih => rw [sum_range_succ, ih]; ring

/-- Over any selection of cut indices `j < R`, sum the variances of the indicators
of a hit strictly after `j`. Each cut contributes at most `miss` beyond its
shadow term, and the sum of all shadow increments is at most `miss`.
Thus a choice of at least a fixed fraction of `R` cuts has average variance
at most a constant times the miss probability. Empty selections are allowed. -/
theorem cut_variance_sum (R : ℕ) (cuts : Finset ℕ) (hcuts : cuts ⊆ range R)
    (u f : ℕ → ℝ) (miss : ℝ) (hu : ∀ j ∈ cuts, 0 ≤ u j)
    (hgap : ∀ j ≤ R, 0 ≤ u j - f j ∧ u j - f j ≤ miss)
    (hgrow : ∀ j < R, u j - f j ≤ u (j+1) - f (j+1))
    (hshadow : ∀ j ∈ cuts, u j * (1-u j) ≤
      (j+1 : ℕ) * ((u (j+1)-f (j+1)) - (u j-f j))) :
    ∑ j ∈ cuts, (1-miss-f j) * (miss+f j) ≤ (R + (cuts.card : ℝ)) * miss := by
  let g := fun j => u j - f j
  have hstep (j : ℕ) (hj : j ∈ cuts) :
      (1-miss-f j) * (miss+f j) ≤ (R : ℝ) * (g (j+1)-g j) + miss := by
    have hjR := mem_range.mp (hcuts hj)
    have h := hgap j hjR.le
    have hdiff : 0 ≤ miss + f j - u j := by linarith only [h.2]
    have hnon : 0 ≤ miss + f j + u j := by linarith only [hdiff, hu j hj]
    have hvar : (1-miss-f j)*(miss+f j) ≤ u j*(1-u j) + miss := by
      nlinarith only [mul_nonneg hdiff hnon, h.1]
    have hjcast : ((j+1 : ℕ) : ℝ) ≤ R := by exact_mod_cast hjR
    have hinc : 0 ≤ g (j+1)-g j := sub_nonneg.mpr (hgrow j hjR)
    exact hvar.trans (add_le_add ((hshadow j hj).trans
      (mul_le_mul_of_nonneg_right hjcast hinc)) le_rfl)
  have hsubset : ∑ j ∈ cuts, (g (j+1)-g j) ≤ ∑ j ∈ range R, (g (j+1)-g j) :=
    sum_le_sum_of_subset_of_nonneg hcuts
      (fun j hj _ => sub_nonneg.mpr (hgrow j (mem_range.mp hj)))
  rw [sum_increments] at hsubset
  have htotal : ∑ j ∈ cuts, (g (j+1)-g j) ≤ miss := by
    have h₀ := (hgap 0 (Nat.zero_le R)).1
    have hR := (hgap R le_rfl).2
    dsimp [g] at hsubset ⊢
    linarith only [hsubset, h₀, hR]
  calc
    _ ≤ _ := sum_le_sum hstep
    _ = (R : ℝ) * (∑ j ∈ cuts, (g (j+1)-g j)) + cuts.card * miss := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left htotal (Nat.cast_nonneg R)) le_rfl


end ChainCutVariance
