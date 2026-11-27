import Mathlib
import ClosureSystems.ShadowVariance
import ClosureSystems.ChainCutVariance

/-!
# The random-cut variance bound for an antichain, with no hypotheses left

Let `F` be an antichain of subsets of an `r`-set. For a uniformly random maximal chain, the chance of
meeting `F` at level `i` is `pr F i = |F_i| / C(r,i)` (the level-`i` member of the chain is uniform,
and a chain meets an antichain at most once). Write `hit F j = Σ_{i ≤ j} pr F i` for the chance of a
hit by level `j` and `miss F = 1 - Σ_{i ≤ r} pr F i` for the chance of no hit (the LYM deficit).
The indicator of a hit strictly above level `j` is then Bernoulli with mean `1 - miss - hit j`.

`cut_variance` proves, for any set of cut levels `J ⊆ {0, …, R-1}` with `R ≤ r`,

    Σ_{j ∈ J} (1 - miss - hit j) (miss + hit j) ≤ (R + |J|) · miss.

This is the random-cut lemma of results/extremal_private_witness.md ("A local antichain has a
predictable side of a random cut"). It was formalized in Research/ChainCutVariance.lean with the
shadow inequality and the level identities as hypotheses; here they are proved
(Research/ShadowVariance.lean and the lemmas below). The chain interpretation of `pr`, `hit` and
`miss` is the standard one and is not part of the formal statement, which is purely about `F`.
-/

open Finset
open scoped FinsetFamily

namespace AntichainCut

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Level `j` of the upward closure of `F`. -/
def up (F : Finset (Finset α)) (j : ℕ) : Finset (Finset α) :=
  (powersetCard j univ).filter (fun S => ∃ f ∈ F, f ⊆ S)

/-- Density of level `j` of the upward closure. -/
noncomputable def u (F : Finset (Finset α)) (j : ℕ) : ℝ :=
  #(up F j) / (Fintype.card α).choose j

/-- Density of the upper shadow of level `j` of the upward closure. -/
noncomputable def σ (F : Finset (Finset α)) (j : ℕ) : ℝ :=
  #(∂⁺ (up F j)) / (Fintype.card α).choose (j + 1)

/-- Chance that a uniform maximal chain meets `F` at level `i`. -/
noncomputable def pr (F : Finset (Finset α)) (i : ℕ) : ℝ :=
  #(F.slice i) / (Fintype.card α).choose i

/-- Chance of a hit at some level `≤ j`. -/
noncomputable def hit (F : Finset (Finset α)) (j : ℕ) : ℝ := ∑ i ∈ range (j + 1), pr F i

/-- Chance of no hit (the LYM deficit). -/
noncomputable def miss (F : Finset (Finset α)) : ℝ :=
  1 - ∑ i ∈ range (Fintype.card α + 1), pr F i

lemma up_subset (F : Finset (Finset α)) (j : ℕ) : up F j ⊆ powersetCard j univ := filter_subset _ _

lemma card_of_mem_up {F : Finset (Finset α)} {j : ℕ} {S : Finset α} (h : S ∈ up F j) : #S = j :=
  (mem_powersetCard.mp (up_subset F j h)).2

lemma u_nonneg (F : Finset (Finset α)) (j : ℕ) : 0 ≤ u F j := by unfold u; positivity

lemma σ_nonneg (F : Finset (Finset α)) (j : ℕ) : 0 ≤ σ F j := by unfold σ; positivity

lemma u_le_one (F : Finset (Finset α)) (j : ℕ) : u F j ≤ 1 := by
  unfold u
  rcases Nat.eq_zero_or_pos ((Fintype.card α).choose j) with h | h
  · rw [h]; simp
  · rw [div_le_one (by exact_mod_cast h)]
    have := card_le_card (up_subset F j)
    rw [card_powersetCard, card_univ] at this
    exact_mod_cast this

/-- The next level of the upward closure is the shadow of this level plus the new members of `F`,
and the two parts are disjoint because `F` is an antichain. -/
lemma card_up_succ {F : Finset (Finset α)} (hF : IsAntichain (· ⊆ ·) (F : Set (Finset α))) (j : ℕ) :
    #(up F (j + 1)) = #(∂⁺ (up F j)) + #(F.slice (j + 1)) := by
  have hset : up F (j + 1) = ∂⁺ (up F j) ∪ F.slice (j + 1) := by
    ext T
    simp only [up, mem_union, mem_filter, mem_powersetCard, subset_univ, true_and, mem_slice,
      mem_upShadow_iff_exists_mem_card_add_one]
    constructor
    · rintro ⟨hT, f, hf, hfT⟩
      by_cases hfeq : f = T
      · right; exact ⟨hfeq ▸ hf, hT⟩
      · left
        obtain ⟨a, ha⟩ : (T \ f).Nonempty := by
          rw [nonempty_iff_ne_empty, Ne, sdiff_eq_empty_iff_subset]
          intro h; exact hfeq (Subset.antisymm hfT h)
        have haT := (mem_sdiff.mp ha).1
        have haf := (mem_sdiff.mp ha).2
        refine ⟨T.erase a, ⟨?_, f, hf, ?_⟩, erase_subset a T, ?_⟩
        · rw [card_erase_of_mem haT, hT]; rfl
        · intro x hx; exact mem_erase.mpr ⟨fun h => haf (h ▸ hx), hfT hx⟩
        · rw [card_erase_of_mem haT, hT]; rfl
    · rintro (⟨S, ⟨hS, f, hf, hfS⟩, hST, hTc⟩ | ⟨hT, hTc⟩)
      · exact ⟨by rw [hTc, hS], f, hf, hfS.trans hST⟩
      · exact ⟨hTc, T, hT, Subset.rfl⟩
  have hdisj : Disjoint (∂⁺ (up F j)) (F.slice (j + 1)) := by
    rw [disjoint_left]
    intro T hT hTF
    rw [mem_upShadow_iff_exists_mem_card_add_one] at hT
    obtain ⟨S, hS, hST, hTc⟩ := hT
    simp only [up, mem_filter] at hS
    obtain ⟨-, f, hf, hfS⟩ := hS
    have hTF' := (mem_slice.mp hTF).1
    have hne : f ≠ T := by
      intro h; subst h
      have := card_le_card hfS; omega
    exact hF hf hTF' hne (hfS.trans hST)
  rw [hset, card_union_of_disjoint hdisj]

/-- `u (j+1) = σ j + pr (j+1)`. -/
lemma u_succ {F : Finset (Finset α)} (hF : IsAntichain (· ⊆ ·) (F : Set (Finset α))) (j : ℕ) :
    u F (j + 1) = σ F j + pr F (j + 1) := by
  simp only [u, σ, pr, card_up_succ hF j, Nat.cast_add, add_div]

/-- Without `∅ ∈ F`, level zero of the upward closure is empty. -/
lemma up_zero {F : Finset (Finset α)} (h0 : ∅ ∉ F) : up F 0 = ∅ := by
  ext S
  simp only [up, mem_filter, mem_powersetCard, subset_univ, true_and, card_eq_zero,
    notMem_empty, iff_false, not_and]
  rintro rfl ⟨f, hf, hfS⟩
  rw [subset_empty] at hfS; subst hfS; exact h0 hf

lemma pr_zero {F : Finset (Finset α)} (h0 : ∅ ∉ F) : pr F 0 = 0 := by
  have : F.slice 0 = ∅ := by
    ext S; simp only [mem_slice, card_eq_zero, notMem_empty, iff_false, not_and]
    rintro hS rfl; exact h0 hS
  simp [pr, this]

/-- The upper shadow of each level is at least as dense, and the gain controls the variance. -/
lemma shadow_growth {F : Finset (Finset α)} (h0 : ∅ ∉ F) {j : ℕ} (hj : j < Fintype.card α) :
    0 ≤ σ F j - u F j ∧ u F j * (1 - u F j) ≤ (j + 1 : ℕ) * (σ F j - u F j) := by
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · have hu0 : u F 0 = 0 := by simp [u, up_zero h0]
    rw [hu0]; have := σ_nonneg F 0; constructor <;> simp [this]
  · have h := ShadowVariance.shadow_ineq (up_subset F j) hjpos hj
    have hu := u_nonneg F j
    have hu1 := u_le_one F j
    change u F j * (1 - u F j) ≤ j * (σ F j - u F j) at h
    have hvar : 0 ≤ u F j * (1 - u F j) := mul_nonneg hu (by linarith)
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hjpos
    have hpos : 0 ≤ σ F j - u F j := by
      by_contra hneg; push_neg at hneg; nlinarith
    refine ⟨hpos, ?_⟩
    push_cast
    nlinarith

/-- The family `up F j ∪ {f ∈ F : |f| > j}` is an antichain, so LYM bounds the density of the closure
at level `j` together with the deeper members of `F`. -/
lemma lym_tail {F : Finset (Finset α)} (hF : IsAntichain (· ⊆ ·) (F : Set (Finset α))) {j : ℕ}
    (hj : j ≤ Fintype.card α) :
    u F j + ∑ i ∈ range (Fintype.card α + 1), (if j < i then pr F i else 0) ≤ 1 := by
  set G := up F j ∪ F.filter (fun f => j < #f) with hG
  have hGanti : IsAntichain (· ⊆ ·) (G : Set (Finset α)) := by
    intro x hx y hy hxy hsub
    simp only [hG, coe_union, coe_filter, Set.mem_union, mem_coe, Set.mem_setOf_eq] at hx hy
    rcases hx with hx | ⟨hxF, hxc⟩ <;> rcases hy with hy | ⟨hyF, hyc⟩
    · exact hxy (eq_of_subset_of_card_le hsub (by rw [card_of_mem_up hx, card_of_mem_up hy]))
    · simp only [up, mem_filter] at hx
      obtain ⟨hxc, f, hf, hfx⟩ := hx
      have hxc' := (mem_powersetCard.mp hxc).2
      have hne : f ≠ y := by
        intro h; subst h; have := card_le_card hfx; omega
      exact hF hf hyF hne (hfx.trans hsub)
    · have := card_le_card hsub; rw [card_of_mem_up hy] at this; omega
    · exact hF hxF hyF hxy hsub
  have hlym := lubell_yamamoto_meshalkin_inequality_sum_card_div_choose (𝕜 := ℝ) hGanti
  have hslice : ∀ i, #(G.slice i) =
      (if i = j then #(up F j) else 0) + (if j < i then #(F.slice i) else 0) := by
    intro i
    have hdisj : Disjoint ((up F j).slice i) ((F.filter (fun f => j < #f)).slice i) := by
      rw [disjoint_left]; intro S hS1 hS2
      have h1 := card_of_mem_up (mem_slice.mp hS1).1
      have h2 := (mem_filter.mp (mem_slice.mp hS2).1).2
      omega
    have hu : G.slice i = (up F j).slice i ∪ (F.filter (fun f => j < #f)).slice i := by
      ext S; simp only [mem_slice, hG, mem_union]; tauto
    rw [hu, card_union_of_disjoint hdisj]
    congr 1
    · split_ifs with hij
      · subst hij; congr 1; ext S; simp only [mem_slice, and_iff_left_iff_imp]
        exact card_of_mem_up
      · rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro S hS; exact hij ((mem_slice.mp hS).2 ▸ card_of_mem_up (mem_slice.mp hS).1)
    · split_ifs with hij
      · congr 1; ext S; simp only [mem_slice, mem_filter]
        constructor
        · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3 ▸ hij⟩, h3⟩
      · rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro S hS
        have h2 := (mem_filter.mp (mem_slice.mp hS).1).2
        exact hij ((mem_slice.mp hS).2 ▸ h2)
  have hsum : ∑ i ∈ range (Fintype.card α + 1), (#(G.slice i) : ℝ) / (Fintype.card α).choose i =
      u F j + ∑ i ∈ range (Fintype.card α + 1), (if j < i then pr F i else 0) := by
    simp only [hslice, Nat.cast_add, add_div, sum_add_distrib]
    congr 1
    · rw [sum_eq_single_of_mem j (mem_range.mpr (by omega))]
      · simp [u]
      · intro i _ hij; simp [hij]
    · apply sum_congr rfl; intro i _; split_ifs <;> simp [pr]
  rw [← hsum]; exact hlym

/-- The excess of the closure density over the hit probability is at most the miss probability. -/
lemma gap_le_miss {F : Finset (Finset α)} (hF : IsAntichain (· ⊆ ·) (F : Set (Finset α))) {j : ℕ}
    (hj : j ≤ Fintype.card α) : u F j - hit F j ≤ miss F := by
  have h := lym_tail hF hj
  have hsplit : ∑ i ∈ range (Fintype.card α + 1), pr F i =
      hit F j + ∑ i ∈ range (Fintype.card α + 1), (if j < i then pr F i else 0) := by
    have hfil : (range (Fintype.card α + 1)).filter (fun i => ¬ j < i) = range (j + 1) := by
      ext i; simp only [mem_filter, mem_range, not_lt]; omega
    rw [hit, ← hfil, ← sum_filter]
    have := sum_filter_add_sum_filter_not (range (Fintype.card α + 1)) (fun i => j < i) (pr F)
    rw [← this]; ring
  rw [miss, hsplit]; linarith

/-- The gap `u j - hit j` grows by exactly the shadow gain `σ j - u j`. -/
lemma gap_succ {F : Finset (Finset α)} (hF : IsAntichain (· ⊆ ·) (F : Set (Finset α))) (j : ℕ) :
    (u F (j + 1) - hit F (j + 1)) - (u F j - hit F j) = σ F j - u F j := by
  rw [u_succ hF, hit, hit, sum_range_succ]; ring

lemma gap_nonneg {F : Finset (Finset α)} (hF : IsAntichain (· ⊆ ·) (F : Set (Finset α)))
    (h0 : ∅ ∉ F) : ∀ j ≤ Fintype.card α, 0 ≤ u F j - hit F j := by
  intro j hj
  induction j with
  | zero => simp [u, hit, up_zero h0, pr_zero h0]
  | succ j ih =>
    have := gap_succ hF j
    have := (shadow_growth h0 (j := j) (by omega)).1
    linarith [ih (by omega)]

/-- **The random-cut variance bound for an antichain.** For cut levels `J ⊆ {0, …, R-1}` with
`R ≤ r`: `Σ_{j ∈ J} (1 - miss - hit j)(miss + hit j) ≤ (R + |J|) · miss`. -/
theorem cut_variance (F : Finset (Finset α)) (hF : IsAntichain (· ⊆ ·) (F : Set (Finset α)))
    (R : ℕ) (hR : R ≤ Fintype.card α) (cuts : Finset ℕ) (hcuts : cuts ⊆ range R) :
    ∑ j ∈ cuts, (1 - miss F - hit F j) * (miss F + hit F j) ≤ (R + #cuts) * miss F := by
  by_cases h0 : ∅ ∈ F
  · -- then `F = {∅}`: every chain hits at level 0
    have hFeq : F = {∅} := by
      ext f; simp only [mem_singleton]
      constructor
      · intro hf; by_contra hne; exact hF h0 hf (Ne.symm hne) (empty_subset f)
      · rintro rfl; exact h0
    have hpr : ∀ i, pr F i = if i = 0 then 1 else 0 := by
      intro i; subst hFeq
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · simp [pr, slice, filter_singleton]
      · have : ({∅} : Finset (Finset α)).slice i = ∅ := by
          ext S; simp only [mem_slice, mem_singleton, notMem_empty, iff_false, not_and]
          rintro rfl; simp; omega
        simp [pr, this, hi.ne']
    have hhit : ∀ j, hit F j = 1 := by
      intro j; simp [hit, hpr, sum_ite_eq']
    have hmiss : miss F = 0 := by simp [miss, hpr, sum_ite_eq']
    simp [hhit, hmiss]
  · apply ChainCutVariance.cut_variance_sum R cuts hcuts (u F) (hit F) (miss F)
    · intro j _; exact u_nonneg F j
    · intro j hj
      exact ⟨gap_nonneg hF h0 j (hj.trans hR), gap_le_miss hF (hj.trans hR)⟩
    · intro j hj
      have := gap_succ hF j
      have := (shadow_growth h0 (j := j) (by omega)).1
      linarith
    · intro j hj
      have hjR := mem_range.mp (hcuts hj)
      rw [gap_succ hF j]
      exact (shadow_growth h0 (j := j) (by omega)).2

end AntichainCut

