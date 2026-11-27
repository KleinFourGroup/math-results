import Mathlib

/-!
# Charging an edge on a chain starting with its two required points

The part of the ground set already present when the edge is encountered has been removed.
The remaining ground is `ground`; `pair` consists of the two distinct required points.
A uniform chain has a uniform subset at each rank. Conditioning on both points being
present gives a uniform subset in the smaller layer of extensions of the pair.
-/

open Finset

namespace ChainEdgeTransfer

variable {α : Type*} [DecidableEq α]

/-- The possible rank-`t` endpoints of a chain started with the required set. -/
def extensions (ground required : Finset α) (t : ℕ) : Finset (Finset α) :=
  (ground.powersetCard t).filter (required ⊆ ·)

/-- Fraction of a finite layer belonging to the specified family. -/
noncomputable def density (layer family : Finset (Finset α)) : ℝ :=
  ((layer ∩ family).card : ℝ) / layer.card

/-- The fraction of all rank-`t` sites that are live and contain the pair equals the
two-point inclusion probability times the live fraction among extensions of the pair.
The endpoint ranks 2 and `ground.card` are included. -/
theorem pair_transfer (ground pair : Finset α) (family : Finset (Finset α))
    {t : ℕ} (hpair : pair ⊆ ground) (hsize : pair.card = 2)
    (ht : 2 ≤ t) (htop : t ≤ ground.card) :
    density (ground.powersetCard t) (extensions ground pair t ∩ family) =
      ((t.choose 2 : ℝ) / ground.card.choose 2) *
        density (extensions ground pair t) family := by
  have hsub : extensions ground pair t ∩ family ⊆ ground.powersetCard t :=
    inter_subset_left.trans (filter_subset _ _)
  have hext : (extensions ground pair t).card = (ground.card - 2).choose (t - 2) := by
    rw [extensions, card_filter_powersetCard_subset _ _ _ hpair (hsize ▸ ht), hsize]
  have h₁ : (0 : ℝ) < ground.card.choose t := by exact_mod_cast Nat.choose_pos htop
  have h₂ : (0 : ℝ) < ground.card.choose 2 := by exact_mod_cast Nat.choose_pos (ht.trans htop)
  have h₃ : (0 : ℝ) < (ground.card - 2).choose (t - 2) := by
    exact_mod_cast Nat.choose_pos (Nat.sub_le_sub_right htop 2)
  have hmul : (ground.card.choose t : ℝ) * t.choose 2 =
      (ground.card.choose 2 : ℝ) * (ground.card - 2).choose (t - 2) := by
    exact_mod_cast Nat.choose_mul (n := ground.card) ht
  unfold density
  rw [inter_eq_right.mpr hsub, card_powersetCard, hext]
  field_simp [ne_of_gt h₁, ne_of_gt h₂, ne_of_gt h₃]
  linear_combination ((extensions ground pair t ∩ family).card : ℝ) * -hmul

/-- One lifted chain pays any finite set of heights. The weights may vary with the
height, as may the live family. The right hand sum is the expected number of live
visits on that chain. For an empty set of heights both sides vanish. -/
theorem sum_pair_charges (ground pair : Finset α) (heights : Finset ℕ)
    (family : ℕ → Finset (Finset α)) (weight : ℕ → ℝ) (cap : ℝ)
    (hpair : pair ⊆ ground) (hsize : pair.card = 2)
    (hrank : ∀ t ∈ heights, 2 ≤ t ∧ t ≤ ground.card)
    (hcharge : ∀ t ∈ heights, weight t * ((t.choose 2 : ℝ) / ground.card.choose 2) ≤ cap) :
    ∑ t ∈ heights, weight t *
        density (ground.powersetCard t) (extensions ground pair t ∩ family t) ≤
      cap * ∑ t ∈ heights, density (extensions ground pair t) (family t) := by
  rw [mul_sum]
  refine sum_le_sum fun t ht => ?_
  rw [pair_transfer ground pair (family t) hpair hsize (hrank t ht).1 (hrank t ht).2,
    ← mul_assoc]
  apply mul_le_mul_of_nonneg_right (hcharge t ht)
  unfold density
  positivity


private theorem scaled_pair_probability (m t z : ℕ) (hm : 2 ≤ m)
    (hz : 0 < z) (ht : t ≤ 2*z) :
    (m : ℝ) / (z : ℝ)^2 * ((t.choose 2 : ℝ) / m.choose 2) ≤ 8 / m := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hz' : (0 : ℝ) < z := by exact_mod_cast hz
  have ht' : (t : ℝ) ≤ 2*z := by exact_mod_cast ht
  have ht_sq : (t : ℝ)^2 ≤ (2*(z : ℝ))^2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg t) ht' 2
  have htop : (t.choose 2 : ℝ) ≤ 2*(z : ℝ)^2 := by
    rw [Nat.cast_choose_two]
    nlinarith only [ht_sq, (Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
  have hbottom : (m : ℝ)^2 / 4 ≤ m.choose 2 := by
    rw [Nat.cast_choose_two]
    nlinarith only [mul_nonneg (Nat.cast_nonneg m) (sub_nonneg.mpr hm')]
  have hmpos : (0 : ℝ) < m := by linarith only [hm']
  calc
    _ ≤ (m : ℝ) / (z : ℝ)^2 * (2*(z : ℝ)^2 / ((m : ℝ)^2/4)) := by
        gcongr
    _ = 8 / m := by field_simp; ring

/-- At heights `t ≤ 2z`, the scale weight `m/z²` times the two-point inclusion
probability is at most `8/m`, where `m` is the remaining ground size. The scale `z`
may depend on the height. After summing, only the single lifted visit count remains. -/
theorem dyadic_edge_charge (ground pair : Finset α) (heights : Finset ℕ)
    (family : ℕ → Finset (Finset α)) (scale : ℕ → ℕ)
    (hpair : pair ⊆ ground) (hsize : pair.card = 2)
    (hrank : ∀ t ∈ heights, 2 ≤ t ∧ t ≤ ground.card)
    (hscale : ∀ t ∈ heights, 0 < scale t ∧ t ≤ 2 * scale t) :
    ∑ t ∈ heights, ((ground.card : ℝ) / (scale t : ℝ)^2) *
        density (ground.powersetCard t) (extensions ground pair t ∩ family t) ≤
      (8 / (ground.card : ℝ)) * ∑ t ∈ heights, density (extensions ground pair t) (family t) := by
  apply sum_pair_charges _ _ _ _ _ _ hpair hsize hrank
  have hm : 2 ≤ ground.card := hsize ▸ card_le_card hpair
  exact fun t ht => scaled_pair_probability _ _ _ hm (hscale t ht).1 (hscale t ht).2


/-- All visits except the last, on a single path. The empty path has no such visits. -/
def followed (times : Finset ℕ) : Finset ℕ :=
  times.filter (fun t => ∃ j ∈ times, t < j)

private lemma card_le_followed_add_one (times : Finset ℕ) :
    times.card ≤ (followed times).card + 1 := by
  by_cases h : times.Nonempty
  · have hsub : times.erase (times.max' h) ⊆ followed times := by
      intro i hi
      obtain ⟨hne, hin⟩ := mem_erase.mp hi
      exact mem_filter.mpr ⟨hin, times.max' h, times.max'_mem h,
        lt_of_le_of_ne (times.le_max' _ hin) hne⟩
    have hcard := card_le_card hsub
    rw [card_erase_of_mem (times.max'_mem h)] at hcard
    omega
  · simp [not_nonempty_iff_eq_empty.mp h]

variable {ω : Type*}

/-- Total mass of outcomes visiting the specified rank. -/
noncomputable def visitMass (paths : Finset ω) (mass : ω → ℝ) (visits : ω → Finset ℕ) (t : ℕ) : ℝ :=
  ∑ p ∈ paths, if t ∈ visits p then mass p else 0

private lemma total_visitMass (paths : Finset ω) (mass : ω → ℝ) (visits : ω → Finset ℕ)
    (heights : Finset ℕ) (hh : ∀ p ∈ paths, visits p ⊆ heights) :
    ∑ t ∈ heights, visitMass paths mass visits t =
      ∑ p ∈ paths, (visits p).card * mass p := by
  unfold visitMass
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (hh p hp), sum_const, nsmul_eq_mul]

/-- If, at every visited rank, the conditional chance of a subsequent visit is at most
`r < 1`, the expected number of visits is at most `1 / (1-r)`. Conditional probabilities
are expressed as inequalities of masses, so ranks of probability zero are covered.
No independence, Markov assumption, or compulsory initial visit is required. -/
theorem restart_bound (paths : Finset ω) (mass : ω → ℝ) (visits : ω → Finset ℕ)
    (heights : Finset ℕ) (r : ℝ) (hr : r < 1)
    (hm : ∀ p ∈ paths, 0 ≤ mass p) (hone : ∑ p ∈ paths, mass p ≤ 1)
    (hh : ∀ p ∈ paths, visits p ⊆ heights)
    (hreturn : ∀ t ∈ heights, visitMass paths mass (fun p => followed (visits p)) t ≤
      r * visitMass paths mass visits t) :
    ∑ t ∈ heights, visitMass paths mass visits t ≤ 1 / (1-r) := by
  have hfollow : ∀ p ∈ paths, followed (visits p) ⊆ heights :=
    fun p hp => (filter_subset _ _).trans (hh p hp)
  have hcount : ∑ t ∈ heights, visitMass paths mass visits t ≤
      ∑ t ∈ heights, visitMass paths mass (fun p => followed (visits p)) t +
        ∑ p ∈ paths, mass p := by
    rw [total_visitMass _ _ _ _ hh, total_visitMass _ _ _ _ hfollow, ← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    have h : ((visits p).card : ℝ) ≤ ((followed (visits p)).card : ℝ) + 1 := by
      exact_mod_cast card_le_followed_add_one (visits p)
    simpa [add_mul] using mul_le_mul_of_nonneg_right h (hm p hp)
  have hsum := sum_le_sum hreturn
  rw [← mul_sum] at hsum
  apply (le_div_iff₀ (by linarith : 0 < 1-r)).mpr
  linarith only [hcount, hsum, hone]


/-- With the rank marginals of a chain started with the pair and a return probability
at most `r`, the total weighted charge of one bad edge is at most `cap / (1-r)`.
In particular the bound has no multiplier for the number of heights. -/
theorem bounded_edge_charge (ground pair : Finset α) (heights : Finset ℕ)
    (family : ℕ → Finset (Finset α)) (weight : ℕ → ℝ) (cap r : ℝ)
    (paths : Finset ω) (mass : ω → ℝ) (visits : ω → Finset ℕ)
    (hpair : pair ⊆ ground) (hsize : pair.card = 2) (hcap : 0 ≤ cap) (hr : r < 1)
    (hrank : ∀ t ∈ heights, 2 ≤ t ∧ t ≤ ground.card)
    (hcharge : ∀ t ∈ heights, weight t * ((t.choose 2 : ℝ) / ground.card.choose 2) ≤ cap)
    (hm : ∀ p ∈ paths, 0 ≤ mass p) (hone : ∑ p ∈ paths, mass p ≤ 1)
    (hh : ∀ p ∈ paths, visits p ⊆ heights)
    (hmarg : ∀ t ∈ heights, density (extensions ground pair t) (family t) =
      visitMass paths mass visits t)
    (hreturn : ∀ t ∈ heights, visitMass paths mass (fun p => followed (visits p)) t ≤
      r * visitMass paths mass visits t) :
    ∑ t ∈ heights, weight t *
        density (ground.powersetCard t) (extensions ground pair t ∩ family t) ≤ cap / (1-r) := by
  apply (sum_pair_charges ground pair heights family weight cap hpair hsize hrank hcharge).trans
  rw [sum_congr rfl hmarg, div_eq_mul_one_div cap]
  exact mul_le_mul_of_nonneg_left (restart_bound paths mass visits heights r hr hm hone hh hreturn) hcap


end ChainEdgeTransfer
