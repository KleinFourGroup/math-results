import Mathlib
import ClosureSystems.G2Product

/-!
# Lemma Θ.1: block factorization of Ω (results/conjecture_theta.md §1)

Plain reading. α is a finite ground set (n = |α| points). For a level m,
* `upperFams α m` (from `G2Product`) are the families U of sets of size > m that are upper-closed above m
  (X ∩ Y ∈ U whenever X, Y ∈ U and |X ∩ Y| > m);
* `forced m U` (from `G2Product`) are the m-sets X ∩ Y with X, Y ∈ U;
* `wt m U = 2^{−|forced m U|}` and `Om m = Σ_{U ∈ upperFams α m} wt m U`, the paper's Ω(m) (Ω(k) is the project's Ω(n));
* `blockFams α m L` are the members of `upperFams α m` all of whose sets have size ≤ m + L, and
  `Ob m L = Σ_{V ∈ blockFams α m L} wt m V` is the block sum Ω_{[m+1, m+L]}.

Main theorem (`block_factor`): Ob m L ≤ Om m ≤ Ob m L · Om (m + L), for all m and all L ≥ 1.
(No hypothesis m + L ≤ n is needed: for m + L ≥ n only the empty family is upper-closed above m + L, so Om (m + L) = 1,
and every family above m is a block family, so Ob m L = Om m. For L = 0 the block sum is 1 and the statement fails in
general; the paper assumes L ≥ 1.)

The proof is the paper's: split U into its part V of size ≤ m + L and its part W above; V is a block family containing
forced_{m+L}(W) and W is upper-closed above m + L; then the principal up-set step on the top level of the block
(Harris, done by the injection (V, R) ↦ V ∖ R as in `G2Product.pow_mul_sum_superset_le_anti`).
-/

open Finset

namespace BlockFactor

open G2Product

variable {α : Type*} [DecidableEq α] [Fintype α]

set_option linter.unusedSectionVars false

/-- The weight 2^{−|forced m U|}. -/
noncomputable def wt (m : ℕ) (U : Finset (Finset α)) : ℝ := (1 / 2 : ℝ) ^ (forced m U).card

variable (α) in
/-- Block families: upper-closed above m, all sets of size ≤ m + L. -/
def blockFams (m L : ℕ) : Finset (Finset (Finset α)) :=
  (upperFams α m).filter (fun V => ∀ X ∈ V, X.card ≤ m + L)

variable (α) in
/-- Ω(m). -/
noncomputable def Om (m : ℕ) : ℝ := ∑ U ∈ upperFams α m, wt m U

variable (α) in
/-- The block sum Ω_{[m+1, m+L]}. -/
noncomputable def Ob (m L : ℕ) : ℝ := ∑ V ∈ blockFams α m L, wt m V

lemma forced_mono (m : ℕ) {U U' : Finset (Finset α)} (h : U ⊆ U') : forced m U ⊆ forced m U' := by
  intro Z hZ
  simp only [forced, mem_filter, mem_image, mem_product] at hZ ⊢
  obtain ⟨⟨p, ⟨hp1, hp2⟩, rfl⟩, hc⟩ := hZ
  exact ⟨⟨p, ⟨h hp1, h hp2⟩, rfl⟩, hc⟩

lemma card_of_mem_forced {m : ℕ} {U : Finset (Finset α)} {Z : Finset α} (hZ : Z ∈ forced m U) : Z.card = m :=
  (mem_filter.1 hZ).2

lemma mem_forced {m : ℕ} {U : Finset (Finset α)} {Z : Finset α} (hZ : Z ∈ forced m U) :
    ∃ X ∈ U, ∃ Y ∈ U, X ∩ Y = Z := by
  simp only [forced, mem_filter, mem_image, mem_product] at hZ
  obtain ⟨⟨p, ⟨hp1, hp2⟩, rfl⟩, _⟩ := hZ
  exact ⟨p.1, hp1, p.2, hp2, rfl⟩

lemma wt_pos (m : ℕ) (U : Finset (Finset α)) : 0 < wt m U := by
  unfold wt; positivity

lemma wt_anti (m : ℕ) {U U' : Finset (Finset α)} (h : U ⊆ U') : wt m U' ≤ wt m U := by
  unfold wt
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (card_le_card (forced_mono m h))

lemma mem_upperFams {m : ℕ} {U : Finset (Finset α)} :
    U ∈ upperFams α m ↔ (∀ X ∈ U, m < X.card) ∧ UpperClosed m U := by
  simp [upperFams]

lemma mem_blockFams {m L : ℕ} {V : Finset (Finset α)} :
    V ∈ blockFams α m L ↔ ((∀ X ∈ V, m < X.card) ∧ UpperClosed m V) ∧ ∀ X ∈ V, X.card ≤ m + L := by
  simp [blockFams, upperFams]

/-- Removing sets of the top size m + L from a block family keeps it a block family. -/
lemma sdiff_top_mem_block {m L : ℕ} {V R : Finset (Finset α)} (hV : V ∈ blockFams α m L)
    (hR : ∀ X ∈ R, X.card = m + L) : V \ R ∈ blockFams α m L := by
  rw [mem_blockFams] at hV ⊢
  obtain ⟨⟨hgt, hUC⟩, hle⟩ := hV
  refine ⟨⟨fun X hX => hgt X (mem_sdiff.1 hX).1, ?_⟩, fun X hX => hle X (mem_sdiff.1 hX).1⟩
  intro X hX Y hY hXY
  rw [mem_sdiff] at hX hY
  refine mem_sdiff.2 ⟨hUC X hX.1 Y hY.1 hXY, fun hR' => ?_⟩
  -- X ∩ Y has size m + L ≥ |X|, so X ∩ Y = X, and X ∉ R
  have hc : (X ∩ Y).card = m + L := hR _ hR'
  have hXle : X.card ≤ m + L := hle X hX.1
  have heq : X ∩ Y = X := eq_of_subset_of_card_le inter_subset_left (by omega)
  exact hX.2 (heq ▸ hR')

/-- **Harris step on the top level of the block.** If every set of A has size m + L, then
  2^{|A|}·Σ_{V ∈ blockFams, A ⊆ V} wt m V ≤ Σ_{V ∈ blockFams} wt m V. -/
lemma pow_mul_sum_block_superset_le {m L : ℕ} (A : Finset (Finset α)) (hA : ∀ X ∈ A, X.card = m + L) :
    (2 : ℝ) ^ A.card * ∑ V ∈ (blockFams α m L).filter (fun V => A ⊆ V), wt m V ≤ Ob α m L := by
  set Sd := (blockFams α m L).filter (fun V => A ⊆ V) with hSd
  set T := Sd ×ˢ A.powerset with hT
  have h1 : (2 : ℝ) ^ A.card * ∑ V ∈ Sd, wt m V = ∑ p ∈ T, wt m p.1 := by
    rw [hT, sum_product, mul_sum]
    refine sum_congr rfl (fun V _ => ?_)
    simp only [sum_const, card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h2 : ∑ p ∈ T, wt m p.1 ≤ ∑ p ∈ T, wt m (p.1 \ p.2) :=
    sum_le_sum (fun p _ => wt_anti m sdiff_subset)
  have hinj : Set.InjOn (fun p : Finset (Finset α) × Finset (Finset α) => p.1 \ p.2) T := by
    intro p hp q hq hpq
    simp only [mem_coe, hT, mem_product, hSd, mem_filter, mem_powerset] at hp hq
    simp only at hpq
    have hAp : A ⊆ p.1 := hp.1.2
    have hAq : A ⊆ q.1 := hq.1.2
    have hTp : p.2 = A \ (p.1 \ p.2) := by
      ext z
      simp only [mem_sdiff, not_and, not_not]
      constructor
      · intro hz
        exact ⟨hp.2 hz, fun _ => hz⟩
      · rintro ⟨hzA, hz⟩
        exact hz (hAp hzA)
    have hTq : q.2 = A \ (q.1 \ q.2) := by
      ext z
      simp only [mem_sdiff, not_and, not_not]
      constructor
      · intro hz
        exact ⟨hq.2 hz, fun _ => hz⟩
      · rintro ⟨hzA, hz⟩
        exact hz (hAq hzA)
    have e2 : p.2 = q.2 := by rw [hTp, hTq, hpq]
    have e1 : p.1 = q.1 := by
      rw [← sdiff_union_of_subset (hp.2.trans hAp), ← sdiff_union_of_subset (hq.2.trans hAq), hpq, e2]
    exact Prod.ext e1 e2
  have h3 : ∑ p ∈ T, wt m (p.1 \ p.2) = ∑ V ∈ T.image (fun p => p.1 \ p.2), wt m V := (sum_image hinj).symm
  have h4 : T.image (fun p => p.1 \ p.2) ⊆ blockFams α m L := by
    intro V hV
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hV
    simp only [hT, mem_product, hSd, mem_filter, mem_powerset] at hp
    exact sdiff_top_mem_block hp.1.1 (fun X hX => hA X (hp.2 hX))
  calc (2 : ℝ) ^ A.card * ∑ V ∈ Sd, wt m V = ∑ p ∈ T, wt m p.1 := h1
    _ ≤ ∑ p ∈ T, wt m (p.1 \ p.2) := h2
    _ = ∑ V ∈ T.image (fun p => p.1 \ p.2), wt m V := h3
    _ ≤ Ob α m L := sum_le_sum_of_subset_of_nonneg h4 (fun V _ _ => (wt_pos m V).le)

/-- The low part of U (sets of size ≤ m + L). -/
def lowPart (m L : ℕ) (U : Finset (Finset α)) : Finset (Finset α) := U.filter (fun X => X.card ≤ m + L)

/-- The high part of U (sets of size > m + L). -/
def highPart (m L : ℕ) (U : Finset (Finset α)) : Finset (Finset α) := U.filter (fun X => m + L < X.card)

lemma lowPart_mem_block {m L : ℕ} {U : Finset (Finset α)} (hU : U ∈ upperFams α m) :
    lowPart m L U ∈ blockFams α m L := by
  rw [mem_upperFams] at hU
  rw [mem_blockFams]
  refine ⟨⟨fun X hX => hU.1 X (mem_filter.1 hX).1, ?_⟩, fun X hX => (mem_filter.1 hX).2⟩
  intro X hX Y hY hXY
  rw [lowPart, mem_filter] at hX hY ⊢
  exact ⟨hU.2 X hX.1 Y hY.1 hXY, le_trans (card_le_card inter_subset_left) hX.2⟩

lemma highPart_mem_upper {m L : ℕ} {U : Finset (Finset α)} (hU : U ∈ upperFams α m) :
    highPart m L U ∈ upperFams α (m + L) := by
  rw [mem_upperFams] at hU ⊢
  refine ⟨fun X hX => (mem_filter.1 hX).2, ?_⟩
  intro X hX Y hY hXY
  rw [highPart, mem_filter] at hX hY ⊢
  exact ⟨hU.2 X hX.1 Y hY.1 (by omega), hXY⟩

lemma forced_high_subset_low {m L : ℕ} (hL : 0 < L) {U : Finset (Finset α)} (hU : U ∈ upperFams α m) :
    forced (m + L) (highPart m L U) ⊆ lowPart m L U := by
  rw [mem_upperFams] at hU
  intro Z hZ
  have hc := card_of_mem_forced hZ
  obtain ⟨X, hX, Y, hY, rfl⟩ := mem_forced hZ
  rw [highPart, mem_filter] at hX hY
  rw [lowPart, mem_filter]
  exact ⟨hU.2 X hX.1 Y hY.1 (by omega), by omega⟩

lemma lowPart_union_highPart (m L : ℕ) (U : Finset (Finset α)) : lowPart m L U ∪ highPart m L U = U := by
  ext X
  simp only [lowPart, highPart, mem_union, mem_filter]
  constructor
  · rintro (h | h) <;> exact h.1
  · intro h
    by_cases hc : X.card ≤ m + L
    · exact Or.inl ⟨h, hc⟩
    · exact Or.inr ⟨h, by omega⟩

/-- **Lemma Θ.1, upper bound.** Ω(m) ≤ Ω_{[m+1, m+L]} · Ω(m + L) for L ≥ 1. -/
theorem block_factor_upper (m L : ℕ) (hL : 0 < L) : Om α m ≤ Ob α m L * Om α (m + L) := by
  set P := (blockFams α m L ×ˢ upperFams α (m + L)).filter (fun p => forced (m + L) p.2 ⊆ p.1) with hP
  set φ : Finset (Finset α) → Finset (Finset α) × Finset (Finset α) :=
    fun U => (lowPart m L U, highPart m L U) with hφ
  -- Step 1: drop the high part from the weight
  have s1 : Om α m ≤ ∑ U ∈ upperFams α m, wt m (φ U).1 := by
    refine sum_le_sum fun U _ => ?_
    exact wt_anti m (filter_subset _ _)
  -- Step 2: U ↦ (low, high) is injective into P
  have hinj : Set.InjOn φ (upperFams α m) := by
    intro U _ U' _ h
    simp only [hφ, Prod.mk.injEq] at h
    rw [← lowPart_union_highPart m L U, ← lowPart_union_highPart m L U', h.1, h.2]
  have hmaps : (upperFams α m).image φ ⊆ P := by
    intro p hp
    obtain ⟨U, hU, rfl⟩ := mem_image.1 hp
    exact mem_filter.2 ⟨mem_product.2 ⟨lowPart_mem_block hU, highPart_mem_upper hU⟩,
      forced_high_subset_low hL hU⟩
  have s2 : ∑ U ∈ upperFams α m, wt m (φ U).1 ≤ ∑ p ∈ P, wt m p.1 := by
    rw [← sum_image (f := fun p : Finset (Finset α) × Finset (Finset α) => wt m p.1) hinj]
    exact sum_le_sum_of_subset_of_nonneg hmaps (fun p _ _ => (wt_pos m p.1).le)
  -- Step 3: sum over W first, then the Harris step for each W
  have s3 : ∑ p ∈ P, wt m p.1 =
      ∑ W ∈ upperFams α (m + L), ∑ V ∈ (blockFams α m L).filter (fun V => forced (m + L) W ⊆ V), wt m V := by
    rw [hP, sum_filter, sum_product_right]
    refine sum_congr rfl fun W _ => ?_
    rw [sum_filter]
  have s4 : ∀ W ∈ upperFams α (m + L),
      ∑ V ∈ (blockFams α m L).filter (fun V => forced (m + L) W ⊆ V), wt m V ≤ Ob α m L * wt (m + L) W := by
    intro W _
    have h := pow_mul_sum_block_superset_le (m := m) (L := L) (forced (m + L) W)
      (fun X hX => card_of_mem_forced hX)
    have h2 : (0 : ℝ) < 2 ^ (forced (m + L) W).card := by positivity
    have e : Ob α m L * wt (m + L) W = Ob α m L / 2 ^ (forced (m + L) W).card := by
      rw [wt, one_div, inv_pow, div_eq_mul_inv]
    rw [e, le_div_iff₀ h2, mul_comm]
    exact h
  calc Om α m ≤ ∑ U ∈ upperFams α m, wt m (φ U).1 := s1
    _ ≤ ∑ p ∈ P, wt m p.1 := s2
    _ = _ := s3
    _ ≤ ∑ W ∈ upperFams α (m + L), Ob α m L * wt (m + L) W := sum_le_sum s4
    _ = Ob α m L * Om α (m + L) := by rw [Om, mul_sum]

/-- **Lemma Θ.1, lower bound.** Ω_{[m+1, m+L]} ≤ Ω(m). -/
theorem block_factor_lower (m L : ℕ) : Ob α m L ≤ Om α m :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun U _ _ => (wt_pos m U).le)

/-- **Lemma Θ.1.** For L ≥ 1: Ω_{[m+1, m+L]} ≤ Ω(m) ≤ Ω_{[m+1, m+L]} · Ω(m + L). -/
theorem block_factor (m L : ℕ) (hL : 0 < L) :
    Ob α m L ≤ Om α m ∧ Om α m ≤ Ob α m L * Om α (m + L) :=
  ⟨block_factor_lower m L, block_factor_upper m L hL⟩

end BlockFactor

