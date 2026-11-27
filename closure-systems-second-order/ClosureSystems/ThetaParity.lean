import Mathlib
import ClosureSystems.T1Closure.Basic

/-!
# Transferring the secondary counting bound to odd dimensions

`Davis.N n` is the number of labelled families of subsets of `Fin n` closed under
pairwise intersection, with no prescribed top or bottom. A family is determined by
its two slices on one coordinate, and each slice remains intersection-closed.
The binomial correction below is exact, including at `k = 0`.
-/

open Finset Davis
open scoped Pointwise

namespace ThetaParity

/-- Splitting off one point costs at most two independent copies of the smaller count. -/
theorem count_succ_le_square (n : ℕ) : N (n + 1) ≤ N n ^ 2 := by
  let T : Finset (Fin (n+1)) := {Fin.last n}
  have hs := Davis.card_fixed_le_slices (1 : Equiv.Perm (Fin (n+1))) T
    (by simp) T.powerset (by
      intro Q hQ
      exact ⟨Q, mem_powerset.mpr hQ, 0, by simp⟩)
  have hdim : Fintype.card (Fin (n+1)) - T.card = n := by simp [T]
  rw [hdim] at hs
  simpa [T, N] using hs

/-- The loss on passing from twice the even middle layer to the odd middle layer
is exactly one `(k+1)`-st of the even middle layer. -/
theorem middle_layer_defect (k : ℕ) :
    2 * ((2*k).choose k : ℝ) - ((2*k+1).choose k : ℝ) =
      ((2*k).choose k : ℝ) / (k+1) := by
  have h := Nat.choose_mul_succ_eq (2*k) k
  rw [show 2*k+1-k = k+1 by omega] at h
  have h' : ((2*k).choose k : ℝ) * (2 * (k : ℝ) + 1) =
      ((2*k+1).choose k : ℝ) * (k+1) := by exact_mod_cast h
  apply (eq_div_iff (by positivity : (k : ℝ)+1 ≠ 0)).mpr
  linarith only [h']

/-- For every `k`, the odd-dimensional excess over its own middle layer is at most
twice the even-dimensional excess plus the exact middle-layer defect. -/
theorem odd_excess_bound (k : ℕ) :
    Real.logb 2 (N (2*k+1)) - (2*k+1).choose k ≤
      2 * (Real.logb 2 (N (2*k)) - (2*k).choose k) + ((2*k).choose k : ℝ) / (k+1) := by
  have hp : (0 : ℝ) < N (2*k+1) := by exact_mod_cast Davis.one_le_N (2*k+1)
  have hn : (N (2*k+1) : ℝ) ≤ (N (2*k) : ℝ)^2 := by exact_mod_cast count_succ_le_square (2*k)
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hp hn
  rw [Real.logb_pow] at hlog
  rw [← middle_layer_defect]
  push_cast at hlog
  linarith only [hlog]

/-- An even error at most `K*s/(2k)` gives an odd error at most
`K_odd*(2s+1)/(2k+1)` for `k ≥ 1`. This applies both to a constant profile
(the Θ conjecture) and to logarithmically growing profiles (the run's bound). -/
theorem transfer_profile (k : ℕ) (hk : 0 < k) (s : ℝ) (hs : 0 ≤ s)
    (heven : Real.logb 2 (N (2*k)) - (2*k).choose k ≤ ((2*k).choose k : ℝ)*s/(2*k)) :
    Real.logb 2 (N (2*k+1)) - (2*k+1).choose k ≤
      ((2*k+1).choose k : ℝ)*(2*s+1)/(2*(k : ℝ)+1) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hkone : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hratio : ((k : ℝ)+1)/k ≤ 2 := (div_le_iff₀ hkpos).mpr (by linarith)
  have h := Nat.choose_mul_succ_eq (2*k) k
  rw [show 2*k+1-k = k+1 by omega] at h
  have hbal : ((2*k).choose k : ℝ)*(2*(k : ℝ)+1) =
      ((2*k+1).choose k : ℝ)*(k+1) := by exact_mod_cast h
  have hnorm : ((2*k).choose k : ℝ)/(k+1) = ((2*k+1).choose k : ℝ)/(2*(k : ℝ)+1) := by
    exact (div_eq_div_iff (by positivity) (by positivity)).mpr hbal
  calc
    _ ≤ 2 * (((2*k).choose k : ℝ)*s/(2*k)) + ((2*k).choose k : ℝ)/(k+1) :=
      (odd_excess_bound k).trans (by gcongr)
    _ = (((2*k).choose k : ℝ)/(k+1)) * ((((k : ℝ)+1)/k)*s+1) := by field_simp
    _ ≤ (((2*k).choose k : ℝ)/(k+1)) * (2*s+1) := by gcongr
    _ = _ := by rw [hnorm]; ring


end ThetaParity
