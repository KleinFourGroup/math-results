import Mathlib

/-!
# The binomial ratio behind Δ (blueprint Section 0)

Proposition V is stated with `Δ = Σ_t (1 - M_t/K') ρ_t`, `M_t = C(m, m/2 + t)`, `K' = M_0`, and uses
`1 - M_t/K' ≥ c₁ min(t²/m, 1)`. With `m = 2k`:

* `binom_ratio`: `C(2k, k+h) (1 + h²/(2k)) ≤ C(2k, k)` for `h ≤ k`. Each step `h → h+1` multiplies by
  `(k-h)/(k+h+1)`, and `(k-h)(2k + (h+1)²) ≤ (k+h+1)(2k + h²)`.
* `one_sub_ratio`: hence `1 - C(2k, k+h)/C(2k, k) ≥ (h²/(2k))/(1 + h²/(2k))`, and `≥ h²/(4k)` when `h² ≤ 2k`.
* `delta_link`: `Σ_t ρ_t (t-k)²/m ≤ 2 Σ_t ρ_t (1 - C(m,t)/C(m,k))` over heights with `(t-k)² ≤ m`: the term
  `ε Σ_t ρ_t (t - lo)²/m` of `PropVDyadic.propV_explicit` is at most `2εΔ`.
-/

open Finset

namespace BinomRatio

/-- **The binomial ratio.** `C(2k, k+h) (1 + h²/(2k)) ≤ C(2k, k)` for `1 ≤ k` and `h ≤ k`. -/
theorem binom_ratio {k : ℕ} (hk : 1 ≤ k) : ∀ h ≤ k,
    ((2 * k).choose (k + h) : ℝ) * (1 + (h : ℝ) ^ 2 / (2 * k)) ≤ ((2 * k).choose k : ℝ) := by
  have hkR : (0:ℝ) < (k:ℝ) := by exact_mod_cast hk
  intro h
  induction h with
  | zero => intro _; simp
  | succ h ih =>
    intro hh
    have ih' := ih (by omega)
    -- C(2k, k+h+1) (k+h+1) = C(2k, k+h) (k-h)
    have hstep : ((2 * k).choose (k + h + 1) : ℝ) * ((k + h + 1 : ℕ) : ℝ) =
        ((2 * k).choose (k + h) : ℝ) * ((k - h : ℕ) : ℝ) := by
      have := Nat.choose_succ_right_eq (2 * k) (k + h)
      rw [show 2 * k - (k + h) = k - h by omega] at this
      exact_mod_cast this
    have hkh : ((k - h : ℕ) : ℝ) = (k:ℝ) - h := by
      rw [Nat.cast_sub (by omega)]
    rw [hkh] at hstep
    have hpos : (0:ℝ) < ((k + h + 1 : ℕ) : ℝ) := by positivity
    have hC0 : (0:ℝ) ≤ ((2 * k).choose (k + h) : ℝ) := Nat.cast_nonneg _
    have hhk : (h:ℝ) + 1 ≤ k := by exact_mod_cast hh
    -- the key inequality (k-h)(2k + (h+1)²) ≤ (k+h+1)(2k + h²)
    have key : ((k:ℝ) - h) * (1 + ((h:ℝ) + 1) ^ 2 / (2 * k)) ≤
        ((k + h + 1 : ℕ) : ℝ) * (1 + (h:ℝ) ^ 2 / (2 * k)) := by
      push_cast
      have h2k : (0:ℝ) < 2 * k := by linarith
      have e1 : ((k:ℝ) - h) * (1 + ((h:ℝ) + 1) ^ 2 / (2 * k)) =
          ((k:ℝ) - h) * (2 * k + ((h:ℝ) + 1) ^ 2) / (2 * k) := by field_simp
      have e2 : ((k:ℝ) + h + 1) * (1 + (h:ℝ) ^ 2 / (2 * k)) =
          ((k:ℝ) + h + 1) * (2 * k + (h:ℝ) ^ 2) / (2 * k) := by field_simp
      rw [e1, e2]
      apply div_le_div_of_nonneg_right _ h2k.le
      have hh0 : (0:ℝ) ≤ h := Nat.cast_nonneg _
      nlinarith
    push_cast at hstep ⊢
    have hgoal : ((2 * k).choose (k + (h + 1)) : ℝ) * (1 + ((h:ℝ) + 1) ^ 2 / (2 * k)) *
        ((k:ℝ) + h + 1) ≤ ((2 * k).choose k : ℝ) * ((k:ℝ) + h + 1) := by
      rw [show k + (h + 1) = k + h + 1 by omega]
      calc ((2 * k).choose (k + h + 1) : ℝ) * (1 + ((h:ℝ) + 1) ^ 2 / (2 * k)) * ((k:ℝ) + h + 1)
          = ((2 * k).choose (k + h + 1) : ℝ) * ((k:ℝ) + h + 1) * (1 + ((h:ℝ) + 1) ^ 2 / (2 * k)) := by
            ring
        _ = ((2 * k).choose (k + h) : ℝ) * (((k:ℝ) - h) * (1 + ((h:ℝ) + 1) ^ 2 / (2 * k))) := by
            rw [hstep]; ring
        _ ≤ ((2 * k).choose (k + h) : ℝ) * (((k:ℝ) + h + 1) * (1 + (h:ℝ) ^ 2 / (2 * k))) := by
            apply mul_le_mul_of_nonneg_left _ hC0
            have := key; push_cast at this; linarith
        _ = ((2 * k).choose (k + h) : ℝ) * (1 + (h:ℝ) ^ 2 / (2 * k)) * ((k:ℝ) + h + 1) := by ring
        _ ≤ ((2 * k).choose k : ℝ) * ((k:ℝ) + h + 1) :=
            mul_le_mul_of_nonneg_right ih' (by positivity)
    exact le_of_mul_le_mul_right hgoal (by positivity)

/-- **`1 - M_h/K' ≥ h²/(4k)` for `h² ≤ 2k`.** -/
theorem one_sub_ratio {k h : ℕ} (hk : 1 ≤ k) (hh : h ≤ k) (hsq : h ^ 2 ≤ 2 * k) :
    (h : ℝ) ^ 2 / (4 * k) ≤ 1 - ((2 * k).choose (k + h) : ℝ) / ((2 * k).choose k : ℝ) := by
  have hkR : (0:ℝ) < (k:ℝ) := by exact_mod_cast hk
  have hK : (0:ℝ) < ((2 * k).choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hr := binom_ratio hk h hh
  have hx : (h : ℝ) ^ 2 / (2 * k) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast hsq
  have hx0 : (0:ℝ) ≤ (h : ℝ) ^ 2 / (2 * k) := by positivity
  set x := (h : ℝ) ^ 2 / (2 * k) with hxdef
  set q := ((2 * k).choose (k + h) : ℝ) / ((2 * k).choose k : ℝ) with hq
  have hq' : q * (1 + x) ≤ 1 := by
    rw [hq, div_mul_eq_mul_div, div_le_one hK]; exact hr
  have h4 : (h : ℝ) ^ 2 / (4 * k) = x / 2 := by rw [hxdef]; field_simp; ring
  rw [h4]
  have hq0 : 0 ≤ q := by positivity
  nlinarith

/-- **The Δ link.** Over heights `t ∈ [k, H]` with `(t - k)² ≤ 2k` and weights `ρ_t ≥ 0`,
`Σ_t ρ_t (t - k)²/(2k) ≤ 2 Σ_t ρ_t (1 - C(2k, t)/C(2k, k))`. -/
theorem delta_link {k H : ℕ} (hk : 1 ≤ k) (hH : H ≤ 2 * k) (ρ : ℕ → ℝ) (hρ : ∀ t, 0 ≤ ρ t)
    (hsq : ∀ t ∈ Icc k H, (t - k) ^ 2 ≤ 2 * k) :
    ∑ t ∈ Icc k H, ρ t * (((t - k : ℕ) : ℝ) ^ 2 / ((2 * k : ℕ) : ℝ)) ≤
      2 * ∑ t ∈ Icc k H, ρ t * (1 - ((2 * k).choose t : ℝ) / ((2 * k).choose k : ℝ)) := by
  rw [mul_sum]
  apply sum_le_sum; intro t ht
  obtain ⟨h1, h2⟩ := mem_Icc.mp ht
  have hkR : (0:ℝ) < (k:ℝ) := by exact_mod_cast hk
  have hh : t - k ≤ k := by omega
  have := one_sub_ratio hk hh (hsq t ht)
  rw [show k + (t - k) = t by omega] at this
  have e : ((t - k : ℕ) : ℝ) ^ 2 / ((2 * k : ℕ) : ℝ) = 2 * (((t - k : ℕ) : ℝ) ^ 2 / (4 * k)) := by
    push_cast; field_simp; ring
  rw [e]
  have := mul_le_mul_of_nonneg_left this (hρ t)
  nlinarith [hρ t]

end BinomRatio

