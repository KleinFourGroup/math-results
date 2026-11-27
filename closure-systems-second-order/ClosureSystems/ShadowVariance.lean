import Mathlib

/-!
# Shadow growth on one level of the Boolean lattice

Ground set: a Fintype `α` with `r = card α` points. For a family `A` of `j`-sets, `N = C(r,j)` and
`a = |A|`, let `bd A j` count ordered pairs `(X, Y)` of `j`-sets with `X ∈ A`, `Y ∉ A`, `|X \ Y| = 1`
(the edge boundary of `A` in the Johnson graph `J(r,j)`). This file proves:

* `iso` (edge isoperimetry): `(r - j) * a * (N - a) ≤ N * bd A j`, by induction on the distance
  `ℓ = |X \ Y|` between `X ∈ A` and `Y ∉ A`;
* `bd_add_le` (double count over `(j+1)`-sets): `bd A j + j * (a * (r - j)) ≤ j * ((j+1) * |∂⁺ A|)`;
* `shadow_ineq`: with `u = a/N` and `σ = |∂⁺ A| / C(r,j+1)`, `u * (1 - u) ≤ j * (σ - u)`.

The last is inequality (2) of results/extremal_private_witness.md with the constant `j` in place of
`j + 1`. It holds for every family of `j`-sets, not only for levels of an upward closure.
-/

open Finset
open scoped FinsetFamily

namespace ShadowVariance

variable {α : Type*} [DecidableEq α]

/-! ## Elementary facts about one swap -/

/-- Two `j`-sets at distance one differ by a single swap. -/
lemma exists_swap {X Z : Finset α} (hXZ : #X = #Z) (h1 : #(X \ Z) = 1) :
    ∃ a ∈ X, a ∉ Z ∧ ∃ b ∈ Z, b ∉ X ∧ Z = insert b (X.erase a) := by
  obtain ⟨a, ha⟩ := card_eq_one.mp h1
  have h2 : #(Z \ X) = 1 := by
    have e1 := card_sdiff_add_card_inter X Z
    have e2 := card_sdiff_add_card_inter Z X
    rw [inter_comm] at e2
    omega
  obtain ⟨b, hb⟩ := card_eq_one.mp h2
  have haX : a ∈ X ∧ a ∉ Z := by
    have : a ∈ X \ Z := by rw [ha]; exact mem_singleton_self a
    exact mem_sdiff.mp this
  have hbZ : b ∈ Z ∧ b ∉ X := by
    have : b ∈ Z \ X := by rw [hb]; exact mem_singleton_self b
    exact mem_sdiff.mp this
  refine ⟨a, haX.1, haX.2, b, hbZ.1, hbZ.2, ?_⟩
  ext y
  simp only [mem_insert, mem_erase]
  constructor
  · intro hy
    by_cases hyX : y ∈ X
    · right; refine ⟨?_, hyX⟩; rintro rfl; exact haX.2 hy
    · left
      have : y ∈ Z \ X := mem_sdiff.mpr ⟨hy, hyX⟩
      rw [hb] at this; exact mem_singleton.mp this
  · rintro (rfl | ⟨hya, hyX⟩)
    · exact hbZ.1
    · by_contra hyZ
      have : y ∈ X \ Z := mem_sdiff.mpr ⟨hyX, hyZ⟩
      rw [ha] at this; exact hya (mem_singleton.mp this)

/-- How the distance to a third set changes under one swap. -/
lemma card_sdiff_swap {X Y : Finset α} {a b : α} (ha : a ∈ X) (hb : b ∉ X) :
    #(insert b (X.erase a) \ Y) + (if a ∈ Y then 0 else 1) =
      #(X \ Y) + (if b ∈ Y then 0 else 1) := by
  have hbe : b ∉ (X \ Y).erase a := by
    intro h; exact hb (mem_sdiff.mp (mem_of_mem_erase h)).1
  have hset : X.erase a \ Y = (X \ Y).erase a := by
    ext y; simp only [mem_sdiff, mem_erase]; tauto
  have hcardXY : #(X \ Y) = #((X \ Y).erase a) + (if a ∈ Y then 0 else 1) := by
    by_cases haY : a ∈ Y
    · rw [if_pos haY, add_zero, erase_eq_of_notMem]
      intro h; exact (mem_sdiff.mp h).2 haY
    · rw [if_neg haY, card_erase_of_mem (mem_sdiff.mpr ⟨ha, haY⟩)]
      have : 0 < #(X \ Y) := card_pos.mpr ⟨a, mem_sdiff.mpr ⟨ha, haY⟩⟩
      omega
  by_cases hbY : b ∈ Y
  · rw [insert_sdiff_of_mem _ hbY, hset, if_pos hbY, hcardXY, add_zero]
  · rw [insert_sdiff_of_notMem _ hbY, hset, card_insert_of_notMem hbe, if_neg hbY, hcardXY]
    ring

/-- A set is determined by what it removes from `X` and what it adds. -/
lemma eq_of_sdiff {X Y : Finset α} : Y = (X \ (X \ Y)) ∪ (Y \ X) := by
  ext y; simp only [mem_union, mem_sdiff]; tauto

lemma card_sdiff_comm {X Y : Finset α} (h : #X = #Y) : #(Y \ X) = #(X \ Y) := by
  have e1 := card_sdiff_add_card_inter X Y
  have e2 := card_sdiff_add_card_inter Y X
  rw [inter_comm] at e2; omega

/-- Moving one step toward `Y`: the swap removes a point outside `Y` and adds a point of `Y`. -/
lemma swap_dist_down {X Y : Finset α} {a b : α} (ha : a ∈ X) (hb : b ∉ X) {ℓ : ℕ}
    (hd : #(X \ Y) = ℓ) (hd' : #(insert b (X.erase a) \ Y) = ℓ - 1) (h1 : 1 ≤ ℓ) :
    a ∉ Y ∧ b ∈ Y := by
  have hc := card_sdiff_swap (Y := Y) ha hb
  rw [hd, hd'] at hc
  by_cases haY : a ∈ Y <;> by_cases hbY : b ∈ Y <;>
    simp only [haY, hbY, if_true, if_false] at hc <;> first | exact ⟨haY, hbY⟩ | omega

/-- Moving one step away from `Y`. -/
lemma swap_dist_up {Z Y : Finset α} {a b : α} (hb : b ∈ Z) (ha : a ∉ Z) {ℓ : ℕ}
    (hd : #(Z \ Y) = ℓ - 1) (hd' : #(insert a (Z.erase b) \ Y) = ℓ) (h1 : 1 ≤ ℓ) :
    b ∈ Y ∧ a ∉ Y := by
  have hc := card_sdiff_swap (Y := Y) hb ha
  rw [hd, hd'] at hc
  by_cases haY : a ∈ Y <;> by_cases hbY : b ∈ Y <;>
    simp only [haY, hbY, if_true, if_false] at hc <;> first | exact ⟨hbY, haY⟩ | omega

lemma sdiff_swap_self {X : Finset α} {a b : α} (ha : a ∈ X) (hb : b ∉ X) :
    X \ insert b (X.erase a) = {a} := by
  ext y; simp only [mem_sdiff, mem_insert, mem_erase, mem_singleton]
  constructor
  · rintro ⟨hyX, hy⟩; by_contra hya; exact hy (Or.inr ⟨hya, hyX⟩)
  · rintro rfl
    refine ⟨ha, ?_⟩
    rintro (h | ⟨h, _⟩)
    · exact hb (h ▸ ha)
    · exact h rfl

lemma swap_sdiff_self {X : Finset α} {a b : α} (hb : b ∉ X) :
    insert b (X.erase a) \ X = {b} := by
  ext y; simp only [mem_sdiff, mem_insert, mem_erase, mem_singleton]
  constructor
  · rintro ⟨h | ⟨_, hyX⟩, hy⟩
    · exact h
    · exact absurd hyX hy
  · rintro rfl; exact ⟨Or.inl rfl, hb⟩

/-! ## Three local counts in the Johnson graph -/

section counts
variable [Fintype α]

/-- If `|X \ Y| = ℓ ≥ 1` for `j`-sets, at least `ℓ²` `j`-sets `Z` are adjacent to `X` and at
distance `ℓ - 1` from `Y`. -/
lemma Zcount {j ℓ : ℕ} {X Y : Finset α} (hX : #X = j) (hY : #Y = j) (hℓ : #(X \ Y) = ℓ)
    (h1 : 1 ≤ ℓ) :
    ℓ * ℓ ≤ #((powersetCard j (univ : Finset α)).filter
      (fun Z => #(X \ Z) = 1 ∧ #(Z \ Y) = ℓ - 1)) := by
  have hYX : #(Y \ X) = ℓ := by rw [card_sdiff_comm (hX.trans hY.symm), hℓ]
  calc ℓ * ℓ = #((X \ Y) ×ˢ (Y \ X)) := by rw [card_product, hℓ, hYX]
    _ ≤ _ := by
      apply card_le_card_of_injOn (fun p => insert p.2 (X.erase p.1))
      · rintro ⟨a, b⟩ hp
        simp only [coe_product, Set.mem_prod, mem_coe, mem_sdiff] at hp
        obtain ⟨⟨haX, haY⟩, ⟨hbY, hbX⟩⟩ := hp
        simp only [coe_filter, Set.mem_setOf_eq, mem_powersetCard, subset_univ, true_and]
        refine ⟨?_, ?_, ?_⟩
        · rw [card_insert_of_notMem (fun h => hbX (mem_of_mem_erase h)), card_erase_of_mem haX]
          have : 0 < #X := card_pos.mpr ⟨a, haX⟩
          omega
        · rw [sdiff_swap_self haX hbX, card_singleton]
        · have hc := card_sdiff_swap (Y := Y) haX hbX
          simp only [haY, hbY, if_false, if_true] at hc
          omega
      · rintro ⟨a, b⟩ hp ⟨a', b'⟩ hp' heq
        simp only [coe_product, Set.mem_prod, mem_coe, mem_sdiff] at hp hp'
        simp only at heq
        have h1 := sdiff_swap_self (b := b) hp.1.1 hp.2.2
        have h2 := sdiff_swap_self (b := b') hp'.1.1 hp'.2.2
        have h3 := swap_sdiff_self (a := a) hp.2.2
        have h4 := swap_sdiff_self (a := a') hp'.2.2
        rw [heq] at h1 h3
        rw [h1] at h2; rw [h3] at h4
        simp only [singleton_inj] at h2 h4
        rw [h2, h4]

/-- For adjacent `X`, `Z = X - a + b`, at most `C(j-1,ℓ-1)·C(r-j-1,ℓ-1)` `j`-sets `Y` lie at
distance `ℓ` from `X` and `ℓ - 1` from `Z`. -/
lemma Ycount {j ℓ : ℕ} {X : Finset α} {a b : α} (hX : #X = j) (ha : a ∈ X) (hb : b ∉ X)
    (h1 : 1 ≤ ℓ) :
    #((powersetCard j (univ : Finset α)).filter
        (fun Y => #(X \ Y) = ℓ ∧ #(insert b (X.erase a) \ Y) = ℓ - 1)) ≤
      (j - 1).choose (ℓ - 1) * (Fintype.card α - j - 1).choose (ℓ - 1) := by
  calc _ ≤ #(powersetCard (ℓ - 1) (X.erase a) ×ˢ powersetCard (ℓ - 1) ((univ \ X).erase b)) := by
        apply card_le_card_of_injOn (fun Y => ((X \ Y).erase a, (Y \ X).erase b))
        · intro Y hY
          simp only [coe_filter, Set.mem_setOf_eq, mem_powersetCard, subset_univ, true_and] at hY
          obtain ⟨hYc, hd, hd'⟩ := hY
          obtain ⟨haY, hbY⟩ := swap_dist_down ha hb hd hd' h1
          simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard]
          refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
          · intro y hy; simp only [mem_erase, mem_sdiff] at hy ⊢; exact ⟨hy.1, hy.2.1⟩
          · rw [card_erase_of_mem (mem_sdiff.mpr ⟨ha, haY⟩), hd]
          · intro y hy
            simp only [mem_erase, mem_sdiff, mem_univ, true_and] at hy ⊢
            exact ⟨hy.1, hy.2.2⟩
          · rw [card_erase_of_mem (mem_sdiff.mpr ⟨hbY, hb⟩), card_sdiff_comm (hX.trans hYc.symm), hd]
        · intro Y₁ hY₁ Y₂ hY₂ heq
          simp only [coe_filter, Set.mem_setOf_eq, mem_powersetCard, subset_univ, true_and]
            at hY₁ hY₂
          obtain ⟨haY₁, hbY₁⟩ := swap_dist_down ha hb hY₁.2.1 hY₁.2.2 h1
          obtain ⟨haY₂, hbY₂⟩ := swap_dist_down ha hb hY₂.2.1 hY₂.2.2 h1
          simp only [Prod.mk.injEq] at heq
          have e1 : X \ Y₁ = X \ Y₂ := by
            rw [← insert_erase (mem_sdiff.mpr ⟨ha, haY₁⟩), ← insert_erase (mem_sdiff.mpr ⟨ha, haY₂⟩),
              heq.1]
          have e2 : Y₁ \ X = Y₂ \ X := by
            rw [← insert_erase (mem_sdiff.mpr ⟨hbY₁, hb⟩), ← insert_erase (mem_sdiff.mpr ⟨hbY₂, hb⟩),
              heq.2]
          rw [eq_of_sdiff (X := X) (Y := Y₁), eq_of_sdiff (X := X) (Y := Y₂), e1, e2]
    _ = _ := by
      rw [card_product, card_powersetCard, card_powersetCard, card_erase_of_mem ha,
        card_erase_of_mem (mem_sdiff.mpr ⟨mem_univ b, hb⟩), card_univ_sdiff, hX]

/-- For `Z, Y` at distance `ℓ - 1`, at most `(j-ℓ+1)(r-j-ℓ+1)` neighbors `X` of `Z` lie at
distance `ℓ` from `Y`. -/
lemma Xcount {j ℓ : ℕ} {Z Y : Finset α} (hZ : #Z = j) (hY : #Y = j) (hd : #(Z \ Y) = ℓ - 1)
    (h1 : 1 ≤ ℓ) :
    #((powersetCard j (univ : Finset α)).filter (fun X => #(X \ Z) = 1 ∧ #(X \ Y) = ℓ)) ≤
      (j - (ℓ - 1)) * (Fintype.card α - j - (ℓ - 1)) := by
  calc _ ≤ #(powersetCard 1 (Z ∩ Y) ×ˢ powersetCard 1 (univ \ (Z ∪ Y))) := by
        apply card_le_card_of_injOn (fun X => (Z \ X, X \ Z))
        · intro X hX
          simp only [coe_filter, Set.mem_setOf_eq, mem_powersetCard, subset_univ, true_and] at hX
          obtain ⟨hXc, hXZ, hd'⟩ := hX
          obtain ⟨b, hbZ, hbX, a, haX, haZ, rfl⟩ :=
            exists_swap (X := Z) (Z := X) (by omega) (by rw [card_sdiff_comm (by omega)]; exact hXZ)
          obtain ⟨hbY, haY⟩ := swap_dist_up hbZ haZ hd hd' h1
          simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard]
          rw [sdiff_swap_self hbZ haZ, swap_sdiff_self haZ]
          refine ⟨⟨?_, card_singleton _⟩, ⟨?_, card_singleton _⟩⟩
          · simp [hbZ, hbY]
          · simp [haZ, haY]
        · intro X₁ _ X₂ _ heq
          simp only [Prod.mk.injEq] at heq
          rw [eq_of_sdiff (X := Z) (Y := X₁), eq_of_sdiff (X := Z) (Y := X₂), heq.1, heq.2]
    _ = _ := by
      have e1 := card_sdiff_add_card_inter Z Y
      have e2 := card_sdiff_add_card Z Y
      rw [card_product, card_powersetCard, card_powersetCard, Nat.choose_one_right,
        Nat.choose_one_right, card_univ_sdiff, ← e2]
      have : #(Z ∩ Y) = j - (ℓ - 1) := by omega
      rw [this, hd, hY]
      congr 1
      omega

/-! ## Pairs at a given distance and the distance recursion -/

/-- Ordered pairs `(X, Y)` with `X ∈ A`, `Y` a `j`-set outside `A`, and `|X \ Y| = ℓ`. -/
def pairs (A : Finset (Finset α)) (j ℓ : ℕ) : Finset (Finset α × Finset α) :=
  (A ×ˢ (powersetCard j univ \ A)).filter (fun p => #(p.1 \ p.2) = ℓ)

/-- The edge boundary of `A` in the Johnson graph `J(r, j)`. -/
def bd (A : Finset (Finset α)) (j : ℕ) : ℕ := #(pairs A j 1)

lemma pairs_card_eq (A : Finset (Finset α)) (j ℓ : ℕ) :
    #(pairs A j ℓ) =
      ∑ X ∈ A, ∑ Y ∈ powersetCard j univ \ A, if #(X \ Y) = ℓ then 1 else 0 := by
  rw [pairs, card_filter, sum_product]

/-- The triple count: `ℓ² P_ℓ ≤ e·C(j-1,ℓ-1)C(r-j-1,ℓ-1) + P_{ℓ-1}·(j-ℓ+1)(r-j-ℓ+1)`. -/
lemma recursion {A : Finset (Finset α)} {j ℓ : ℕ} (hA : A ⊆ powersetCard j univ) (h1 : 1 ≤ ℓ) :
    ℓ * ℓ * #(pairs A j ℓ) ≤
      bd A j * ((j - 1).choose (ℓ - 1) * (Fintype.card α - j - 1).choose (ℓ - 1)) +
      #(pairs A j (ℓ - 1)) * ((j - (ℓ - 1)) * (Fintype.card α - j - (ℓ - 1))) := by
  set L := powersetCard j (univ : Finset α) with hL
  set cα := (j - 1).choose (ℓ - 1) * (Fintype.card α - j - 1).choose (ℓ - 1)
  set cβ := (j - (ℓ - 1)) * (Fintype.card α - j - (ℓ - 1))
  have hcard : ∀ {X}, X ∈ L → #X = j := fun h => (mem_powersetCard.mp h).2
  -- every pair has at least ℓ² intermediate neighbors
  have step1 : ℓ * ℓ * #(pairs A j ℓ) ≤ ∑ X ∈ A, ∑ Y ∈ L \ A, ∑ Z ∈ L,
      if #(X \ Y) = ℓ ∧ (#(X \ Z) = 1 ∧ #(Z \ Y) = ℓ - 1) then 1 else 0 := by
    rw [pairs_card_eq, mul_sum]
    apply sum_le_sum; intro X hX
    rw [mul_sum]; apply sum_le_sum; intro Y hY
    by_cases hd : #(X \ Y) = ℓ
    · simp only [hd, if_true, true_and, mul_one]
      rw [← card_filter]
      exact Zcount (hcard (hA hX)) (hcard (mem_sdiff.mp hY).1) hd h1
    · simp [hd]
  -- split the intermediate point by membership in `A`
  have split : ∀ X Y, ∑ Z ∈ L,
      (if #(X \ Y) = ℓ ∧ (#(X \ Z) = 1 ∧ #(Z \ Y) = ℓ - 1) then 1 else 0) =
      ∑ Z ∈ L \ A, (if #(X \ Y) = ℓ ∧ (#(X \ Z) = 1 ∧ #(Z \ Y) = ℓ - 1) then 1 else 0) +
      ∑ Z ∈ A, (if #(X \ Y) = ℓ ∧ (#(X \ Z) = 1 ∧ #(Z \ Y) = ℓ - 1) then 1 else 0) :=
    fun X Y => (sum_sdiff hA).symm
  -- intermediate point outside `A`: charge the boundary edge `(X, Z)`
  have out : ∑ X ∈ A, ∑ Y ∈ L \ A, ∑ Z ∈ L \ A,
      (if #(X \ Y) = ℓ ∧ (#(X \ Z) = 1 ∧ #(Z \ Y) = ℓ - 1) then 1 else 0) ≤ bd A j * cα := by
    rw [bd, pairs_card_eq, sum_mul]
    apply sum_le_sum; intro X hX
    rw [sum_comm, sum_mul]
    apply sum_le_sum; intro Z hZ
    calc ∑ Y ∈ L \ A, (if #(X \ Y) = ℓ ∧ (#(X \ Z) = 1 ∧ #(Z \ Y) = ℓ - 1) then 1 else 0)
        ≤ ∑ Y ∈ L, (if #(X \ Y) = ℓ ∧ (#(X \ Z) = 1 ∧ #(Z \ Y) = ℓ - 1) then 1 else 0) :=
          sum_le_sum_of_subset sdiff_subset
      _ ≤ (if #(X \ Z) = 1 then 1 else 0) * cα := by
          by_cases hXZ : #(X \ Z) = 1
          · simp only [hXZ, true_and, if_true, one_mul]
            rw [← card_filter]
            obtain ⟨a, haX, -, b, -, hbX, rfl⟩ :=
              exists_swap ((hcard (hA hX)).trans (hcard (mem_sdiff.mp hZ).1).symm) hXZ
            exact Ycount (hcard (hA hX)) haX hbX h1
          · simp [hXZ]
  -- intermediate point inside `A`: charge the pair `(Z, Y)` at distance `ℓ - 1`
  have inn : ∑ X ∈ A, ∑ Y ∈ L \ A, ∑ Z ∈ A,
      (if #(X \ Y) = ℓ ∧ (#(X \ Z) = 1 ∧ #(Z \ Y) = ℓ - 1) then 1 else 0) ≤
        #(pairs A j (ℓ - 1)) * cβ := by
    rw [pairs_card_eq, sum_mul]
    calc ∑ X ∈ A, ∑ Y ∈ L \ A, ∑ Z ∈ A,
          (if #(X \ Y) = ℓ ∧ (#(X \ Z) = 1 ∧ #(Z \ Y) = ℓ - 1) then 1 else 0)
        = ∑ Z ∈ A, ∑ Y ∈ L \ A, ∑ X ∈ A,
          (if #(X \ Y) = ℓ ∧ (#(X \ Z) = 1 ∧ #(Z \ Y) = ℓ - 1) then 1 else 0) := by
          refine (sum_congr rfl fun X _ => sum_comm).trans ?_
          rw [sum_comm]
          exact sum_congr rfl fun Z _ => sum_comm
      _ ≤ _ := by
          apply sum_le_sum; intro Z hZ
          rw [sum_mul]
          apply sum_le_sum; intro Y hY
          calc ∑ X ∈ A, (if #(X \ Y) = ℓ ∧ (#(X \ Z) = 1 ∧ #(Z \ Y) = ℓ - 1) then 1 else 0)
              ≤ ∑ X ∈ L, (if #(X \ Y) = ℓ ∧ (#(X \ Z) = 1 ∧ #(Z \ Y) = ℓ - 1) then 1 else 0) :=
                sum_le_sum_of_subset hA
            _ ≤ (if #(Z \ Y) = ℓ - 1 then 1 else 0) * cβ := by
                by_cases hZY : #(Z \ Y) = ℓ - 1
                · simp only [hZY, and_true, if_true, one_mul]
                  have : ∀ X, (#(X \ Y) = ℓ ∧ #(X \ Z) = 1) ↔ (#(X \ Z) = 1 ∧ #(X \ Y) = ℓ) :=
                    fun X => and_comm
                  simp only [this]
                  rw [← card_filter]
                  exact Xcount (hcard (hA hZ)) (hcard (mem_sdiff.mp hY).1) hZY h1
                · simp [hZY]
  calc ℓ * ℓ * #(pairs A j ℓ) ≤ _ := step1
    _ = _ := by simp only [split, sum_add_distrib]
    _ ≤ bd A j * cα + #(pairs A j (ℓ - 1)) * cβ := add_le_add out inn

lemma pairs_zero {A : Finset (Finset α)} {j : ℕ} (hA : A ⊆ powersetCard j univ) :
    #(pairs A j 0) = 0 := by
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  rintro ⟨X, Y⟩ h
  simp only [pairs, mem_filter, mem_product, mem_sdiff, mem_powersetCard, subset_univ, true_and]
    at h
  obtain ⟨⟨hX, hYc, hYA⟩, hd⟩ := h
  have hsub : X ⊆ Y := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hd)
  have hXc := (mem_powersetCard.mp (hA hX)).2
  have : X = Y := eq_of_subset_of_card_le hsub (by rw [hXc, hYc])
  exact hYA (this ▸ hX)

/-- The normalized count of pairs at distance `ℓ` grows at most linearly in `ℓ`:
`P_ℓ · j(r-j) ≤ ℓ · e · C(j,ℓ) C(r-j,ℓ)`. -/
lemma pairs_bound {A : Finset (Finset α)} {j : ℕ} (hA : A ⊆ powersetCard j univ)
    (hj : 1 ≤ j) (hjr : j < Fintype.card α) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    #(pairs A j ℓ) * (j * (Fintype.card α - j)) ≤
      ℓ * bd A j * (j.choose ℓ * (Fintype.card α - j).choose ℓ) := by
  set r := Fintype.card α with hr
  induction ℓ, hℓ using Nat.le_induction with
  | base => simp [bd, Nat.choose_one_right]
  | succ ℓ hℓ ih =>
    have hrec := recursion (ℓ := ℓ + 1) hA (by omega)
    simp only [Nat.add_sub_cancel] at hrec
    have iα : (j - 1).choose ℓ * (r - j - 1).choose ℓ * (j * (r - j)) =
        (ℓ + 1) * (ℓ + 1) * (j.choose (ℓ + 1) * (r - j).choose (ℓ + 1)) := by
      have e1 := Nat.add_one_mul_choose_eq (j - 1) ℓ
      have e2 := Nat.add_one_mul_choose_eq (r - j - 1) ℓ
      rw [Nat.sub_add_cancel hj] at e1
      rw [Nat.sub_add_cancel (by omega : 1 ≤ r - j)] at e2
      calc _ = (j * (j - 1).choose ℓ) * ((r - j) * (r - j - 1).choose ℓ) := by ring
        _ = _ := by rw [e1, e2]; ring
    have iβ : (j - ℓ) * (r - j - ℓ) * (j.choose ℓ * (r - j).choose ℓ) =
        (ℓ + 1) * (ℓ + 1) * (j.choose (ℓ + 1) * (r - j).choose (ℓ + 1)) := by
      have e1 := Nat.choose_succ_right_eq j ℓ
      have e2 := Nat.choose_succ_right_eq (r - j) ℓ
      calc _ = (j.choose ℓ * (j - ℓ)) * ((r - j).choose ℓ * (r - j - ℓ)) := by ring
        _ = _ := by rw [← e1, ← e2]; ring
    set K' := j.choose (ℓ + 1) * (r - j).choose (ℓ + 1)
    set e := bd A j
    have key : (ℓ + 1) * (ℓ + 1) * (#(pairs A j (ℓ + 1)) * (j * (r - j))) ≤
        (ℓ + 1) * (ℓ + 1) * ((ℓ + 1) * e * K') := by
      calc (ℓ + 1) * (ℓ + 1) * (#(pairs A j (ℓ + 1)) * (j * (r - j)))
          = ((ℓ + 1) * (ℓ + 1) * #(pairs A j (ℓ + 1))) * (j * (r - j)) := by ring
        _ ≤ (e * ((j - 1).choose ℓ * (r - j - 1).choose ℓ) +
              #(pairs A j ℓ) * ((j - ℓ) * (r - j - ℓ))) * (j * (r - j)) :=
            Nat.mul_le_mul_right _ hrec
        _ = e * ((j - 1).choose ℓ * (r - j - 1).choose ℓ * (j * (r - j))) +
            (j - ℓ) * (r - j - ℓ) * (#(pairs A j ℓ) * (j * (r - j))) := by ring
        _ ≤ e * ((j - 1).choose ℓ * (r - j - 1).choose ℓ * (j * (r - j))) +
            (j - ℓ) * (r - j - ℓ) * (ℓ * e * (j.choose ℓ * (r - j).choose ℓ)) := by gcongr
        _ = (ℓ + 1) * (ℓ + 1) * ((ℓ + 1) * e * K') := by
            rw [iα]
            have : (j - ℓ) * (r - j - ℓ) * (ℓ * e * (j.choose ℓ * (r - j).choose ℓ)) =
                ℓ * e * ((j - ℓ) * (r - j - ℓ) * (j.choose ℓ * (r - j).choose ℓ)) := by ring
            rw [this, iβ]; ring
    exact Nat.le_of_mul_le_mul_left key (by positivity)

/-- Pairs `X ∈ A`, `Y ∉ A` split by their distance, which is at most `j`. -/
lemma card_mul_eq_sum_pairs {A : Finset (Finset α)} {j : ℕ} (hA : A ⊆ powersetCard j univ) :
    #A * ((Fintype.card α).choose j - #A) = ∑ ℓ ∈ range (j + 1), #(pairs A j ℓ) := by
  have h := card_eq_sum_card_fiberwise (s := A ×ˢ (powersetCard j (univ : Finset α) \ A))
    (t := range (j + 1)) (f := fun p => #(p.1 \ p.2)) (by
      rintro ⟨X, Y⟩ hp
      simp only [coe_product, Set.mem_prod, mem_coe] at hp
      simp only [coe_range, Set.mem_Iio]
      have := card_le_card (sdiff_subset (s := X) (t := Y))
      have hX := (mem_powersetCard.mp (hA hp.1)).2
      omega)
  rw [card_product, card_sdiff_of_subset hA, card_powersetCard, card_univ] at h
  rw [h]; rfl

/-- The diagonal Vandermonde sum `Σ_ℓ C(j,ℓ) C(m,ℓ) = C(m+j, j)`. -/
lemma vandermonde_diag (j m : ℕ) :
    ∑ ℓ ∈ range (j + 1), j.choose ℓ * m.choose ℓ = (m + j).choose j := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl
  intro ℓ hℓ
  have : ℓ ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hℓ)
  simp only
  rw [Nat.choose_symm this, mul_comm]

/-- **Edge isoperimetry in the Johnson graph.** For a family `A` of `j`-sets of an `r`-set,
`(r - j) · |A| · (N - |A|) ≤ N · e(A, Aᶜ)`, `N = C(r, j)`. -/
theorem iso {A : Finset (Finset α)} {j : ℕ} (hA : A ⊆ powersetCard j univ) :
    (Fintype.card α - j) * #A * ((Fintype.card α).choose j - #A) ≤
      (Fintype.card α).choose j * bd A j := by
  set r := Fintype.card α with hr
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have hle : #A ≤ 1 := by
      have := card_le_card hA; simpa using this
    have h0 : #A * (r.choose 0 - #A) = 0 := by
      rw [Nat.choose_zero_right]; interval_cases h : #A <;> simp
    calc _ = (r - 0) * (#A * (r.choose 0 - #A)) := by ring
      _ = 0 := by rw [h0, mul_zero]
      _ ≤ _ := Nat.zero_le _
  rcases lt_or_ge j r with hjr | hjr
  · have hsum := card_mul_eq_sum_pairs hA
    have hv := vandermonde_diag j (r - j)
    rw [Nat.sub_add_cancel hjr.le] at hv
    have key : j * ((r - j) * #A * (r.choose j - #A)) ≤ j * (r.choose j * bd A j) := by
      calc j * ((r - j) * #A * (r.choose j - #A))
          = (#A * (r.choose j - #A)) * (j * (r - j)) := by ring
        _ = ∑ ℓ ∈ range (j + 1), #(pairs A j ℓ) * (j * (r - j)) := by rw [hsum, sum_mul]
        _ ≤ ∑ ℓ ∈ range (j + 1), j * bd A j * (j.choose ℓ * (r - j).choose ℓ) := by
            apply sum_le_sum; intro ℓ hℓ
            rcases Nat.eq_zero_or_pos ℓ with rfl | hℓpos
            · rw [pairs_zero hA]; simp
            · calc _ ≤ ℓ * bd A j * (j.choose ℓ * (r - j).choose ℓ) :=
                    pairs_bound hA hj hjr ℓ hℓpos
                _ ≤ _ := by
                  have : ℓ ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hℓ)
                  gcongr
        _ = j * (r.choose j * bd A j) := by rw [← mul_sum, hv]; ring
    exact Nat.le_of_mul_le_mul_left key hj
  · rw [Nat.sub_eq_zero_of_le hjr]; simp

/-! ## The double count over `(j+1)`-sets -/

/-- Two distinct `j`-sets lie in a common `(j+1)`-set exactly when they are adjacent, and then in
exactly one. -/
lemma card_common_up {X Y : Finset α} {j : ℕ} (hX : #X = j) (hY : #Y = j) (hne : X ≠ Y) :
    #((powersetCard (j + 1) (univ : Finset α)).filter (fun T => X ⊆ T ∧ Y ⊆ T)) =
      if #(X \ Y) = 1 then 1 else 0 := by
  have hu : #(X ∪ Y) = j + #(X \ Y) := by
    have h := card_sdiff_add_card Y X
    rw [union_comm, card_sdiff_comm (hX.trans hY.symm)] at h
    omega
  have hpos : 1 ≤ #(X \ Y) := by
    rw [Nat.one_le_iff_ne_zero]; intro h
    have hsub : X ⊆ Y := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h)
    exact hne (eq_of_subset_of_card_le hsub (by omega))
  split_ifs with h1
  · rw [card_eq_one]
    refine ⟨X ∪ Y, ?_⟩
    ext T
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨hT, hXT, hYT⟩
      exact (eq_of_subset_of_card_le (union_subset hXT hYT) (by omega)).symm
    · rintro rfl; exact ⟨by omega, subset_union_left, subset_union_right⟩
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro T hT ⟨hXT, hYT⟩
    have := card_le_card (union_subset hXT hYT)
    rw [(mem_powersetCard.mp hT).2] at this
    omega

/-- A `j`-set has exactly `r - j` supersets of size `j + 1`. -/
lemma card_up_supersets {X : Finset α} {j : ℕ} (hX : #X = j) :
    #((powersetCard (j + 1) (univ : Finset α)).filter (fun T => X ⊆ T)) =
      Fintype.card α - j := by
  have hset : (powersetCard (j + 1) (univ : Finset α)).filter (fun T => X ⊆ T) =
      (univ \ X).image (fun x => insert x X) := by
    ext T
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and, mem_image, mem_sdiff, mem_univ]
    constructor
    · rintro ⟨hT, hXT⟩
      have h1 : #(T \ X) = 1 := by have := card_sdiff_add_card_eq_card hXT; omega
      obtain ⟨x, hx⟩ := card_eq_one.mp h1
      have hxT : x ∈ T \ X := by rw [hx]; exact mem_singleton_self x
      refine ⟨x, (mem_sdiff.mp hxT).2, ?_⟩
      apply eq_of_subset_of_card_le
      · exact insert_subset (mem_sdiff.mp hxT).1 hXT
      · rw [card_insert_of_notMem (mem_sdiff.mp hxT).2]; omega
    · rintro ⟨x, hx, rfl⟩
      exact ⟨by rw [card_insert_of_notMem hx, hX], subset_insert x X⟩
  rw [hset, card_image_of_injOn, card_univ_sdiff, hX]
  intro x hx y hy hxy
  simp only [coe_sdiff, Set.mem_diff, mem_coe, mem_univ, true_and] at hx hy
  have : x ∈ insert y X := by
    have h := hxy; simp only at h; rw [← h]; exact mem_insert_self x X
  rcases mem_insert.mp this with h | h
  · exact h
  · exact absurd h hx

/-- **The upper double count.** `e(A, Aᶜ) + j·|A|·(r-j) ≤ j·(j+1)·|∂⁺ A|`. -/
theorem bd_add_le {A : Finset (Finset α)} {j : ℕ} (hA : A ⊆ powersetCard j univ) :
    bd A j + j * (#A * (Fintype.card α - j)) ≤ j * ((j + 1) * #(∂⁺ A)) := by
  set L := powersetCard j (univ : Finset α) with hL
  set U := powersetCard (j + 1) (univ : Finset α) with hU
  have hcard : ∀ {X}, X ∈ L → #X = j := fun h => (mem_powersetCard.mp h).2
  set t : Finset α → ℕ := fun T => #(A.filter (· ⊆ T)) with ht
  set w : Finset α → ℕ := fun T => #((L \ A).filter (· ⊆ T)) with hw
  have hbd : bd A j = ∑ T ∈ U, t T * w T := by
    rw [bd, pairs_card_eq]
    calc ∑ X ∈ A, ∑ Y ∈ L \ A, (if #(X \ Y) = 1 then 1 else 0)
        = ∑ X ∈ A, ∑ Y ∈ L \ A, ∑ T ∈ U, (if X ⊆ T ∧ Y ⊆ T then 1 else 0) := by
          apply sum_congr rfl; intro X hX; apply sum_congr rfl; intro Y hY
          rw [← card_filter, card_common_up (hcard (hA hX)) (hcard (mem_sdiff.mp hY).1)]
          rintro rfl; exact (mem_sdiff.mp hY).2 hX
      _ = ∑ T ∈ U, ∑ X ∈ A, ∑ Y ∈ L \ A, (if X ⊆ T ∧ Y ⊆ T then 1 else 0) := by
          refine (sum_congr rfl fun X _ => sum_comm).trans ?_
          exact sum_comm
      _ = ∑ T ∈ U, t T * w T := by
          apply sum_congr rfl; intro T _
          simp only [t, w, card_filter, sum_mul_sum]
          apply sum_congr rfl; intro X _; apply sum_congr rfl; intro Y _
          split_ifs <;> simp_all
  have htw : ∀ T ∈ U, t T + w T = j + 1 := by
    intro T hT
    have hsplit : L.filter (· ⊆ T) = A.filter (· ⊆ T) ∪ (L \ A).filter (· ⊆ T) := by
      rw [← filter_union, union_sdiff_of_subset hA]
    have hdisj : Disjoint (A.filter (· ⊆ T)) ((L \ A).filter (· ⊆ T)) :=
      disjoint_filter_filter disjoint_sdiff
    have hpow : L.filter (· ⊆ T) = powersetCard j T := by
      ext Y; simp only [mem_filter, mem_powersetCard, subset_univ, true_and, hL]; tauto
    have := card_union_of_disjoint hdisj
    rw [← hsplit, hpow, card_powersetCard, (mem_powersetCard.mp hT).2,
      Nat.choose_succ_self_right] at this
    simp only [t, w]; omega
  have hsumt : ∑ T ∈ U, t T = #A * (Fintype.card α - j) := by
    calc ∑ T ∈ U, t T = ∑ T ∈ U, ∑ X ∈ A, (if X ⊆ T then 1 else 0) := by
          simp only [t, card_filter]
      _ = ∑ X ∈ A, ∑ T ∈ U, (if X ⊆ T then 1 else 0) := sum_comm
      _ = ∑ X ∈ A, (Fintype.card α - j) := by
          apply sum_congr rfl; intro X hX
          rw [← card_filter, card_up_supersets (hcard (hA hX))]
      _ = _ := by rw [sum_const, smul_eq_mul]
  have hpt : ∀ T ∈ U, t T * w T + j * t T ≤ if T ∈ ∂⁺ A then j * (j + 1) else 0 := by
    intro T hT
    have h := htw T hT
    by_cases ht0 : t T = 0
    · simp [ht0]
    · have hmem : T ∈ ∂⁺ A := by
        obtain ⟨X, hX⟩ : (A.filter (· ⊆ T)).Nonempty := card_pos.mp (Nat.pos_of_ne_zero ht0)
        rw [mem_filter] at hX
        rw [mem_upShadow_iff_exists_mem_card_add_one]
        exact ⟨X, hX.1, hX.2, by rw [(mem_powersetCard.mp hT).2, hcard (hA hX.1)]⟩
      rw [if_pos hmem]
      have hle : t T * w T ≤ j * w T := by
        rcases Nat.eq_zero_or_pos (w T) with hw0 | hw0
        · rw [hw0]; simp
        · exact Nat.mul_le_mul_right _ (by omega)
      calc t T * w T + j * t T ≤ j * w T + j * t T := by omega
        _ = j * (t T + w T) := by ring
        _ = j * (j + 1) := by rw [h]
  calc bd A j + j * (#A * (Fintype.card α - j))
      = ∑ T ∈ U, (t T * w T + j * t T) := by rw [hbd, ← hsumt, mul_sum, ← sum_add_distrib]
    _ ≤ ∑ T ∈ U, (if T ∈ ∂⁺ A then j * (j + 1) else 0) := sum_le_sum hpt
    _ = j * (j + 1) * #(U.filter (· ∈ ∂⁺ A)) := by
        rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
    _ ≤ j * (j + 1) * #(∂⁺ A) := by
        gcongr
        intro T hT; exact (mem_filter.mp hT).2
    _ = j * ((j + 1) * #(∂⁺ A)) := by ring

/-! ## The shadow inequality in densities -/

/-- **Shadow growth controls the variance.** For any family `A` of `j`-sets of an `r`-set with
`1 ≤ j < r`, its density `u = |A|/C(r,j)` and the density `σ = |∂⁺A|/C(r,j+1)` of its upper shadow
satisfy `u(1-u) ≤ j(σ-u)`. -/
theorem shadow_ineq {A : Finset (Finset α)} {j : ℕ} (hA : A ⊆ powersetCard j univ) (hj : 1 ≤ j)
    (hjr : j < Fintype.card α) :
    ((#A : ℝ) / (Fintype.card α).choose j) * (1 - (#A : ℝ) / (Fintype.card α).choose j) ≤
      j * ((#(∂⁺ A) : ℝ) / (Fintype.card α).choose (j + 1) -
        (#A : ℝ) / (Fintype.card α).choose j) := by
  set r := Fintype.card α with hr
  have hiso := iso hA
  have hup := bd_add_le hA
  have hNpos : 0 < r.choose j := Nat.choose_pos hjr.le
  have hMpos : 0 < r.choose (j + 1) := Nat.choose_pos hjr
  have hNM : r.choose (j + 1) * (j + 1) = r.choose j * (r - j) := Nat.choose_succ_right_eq r j
  have hAle : #A ≤ r.choose j := by
    have := card_le_card hA; simpa [card_powersetCard] using this
  set N : ℝ := ((r.choose j : ℕ) : ℝ) with hN
  set M : ℝ := ((r.choose (j + 1) : ℕ) : ℝ) with hM
  set a : ℝ := ((#A : ℕ) : ℝ) with ha
  set s : ℝ := ((#(∂⁺ A) : ℕ) : ℝ) with hs
  set e : ℝ := ((bd A j : ℕ) : ℝ) with he
  set d : ℝ := ((r - j : ℕ) : ℝ) with hd
  have hN0 : 0 < N := by simp only [hN]; exact_mod_cast hNpos
  have hd0 : 0 < d := by simp only [hd]; exact_mod_cast Nat.sub_pos_of_lt hjr
  have hiso' : d * a * (N - a) ≤ N * e := by
    have h : (((r - j) * #A * (r.choose j - #A) : ℕ) : ℝ) ≤ ((r.choose j * bd A j : ℕ) : ℝ) :=
      by exact_mod_cast hiso
    push_cast [Nat.cast_sub hAle] at h
    simpa [hN, ha, he, hd] using h
  have hup' : e + j * (a * d) ≤ j * ((j + 1) * s) := by
    have h : ((bd A j + j * (#A * (r - j)) : ℕ) : ℝ) ≤ ((j * ((j + 1) * #(∂⁺ A)) : ℕ) : ℝ) :=
      by exact_mod_cast hup
    push_cast at h
    simpa [ha, he, hd, hs] using h
  have hNM' : M * (j + 1) = N * d := by
    simp only [hM, hN, hd]; exact_mod_cast hNM
  have hMeq : M = N * d / (j + 1) := by
    rw [eq_div_iff (by positivity)]; exact hNM'
  calc a / N * (1 - a / N) = (d * a * (N - a)) / (d * N * N) := by field_simp
    _ ≤ (N * e) / (d * N * N) := by gcongr
    _ = e / (d * N) := by field_simp
    _ ≤ (j * ((j + 1) * s) - j * (a * d)) / (d * N) := by gcongr; linarith
    _ = j * (s / M - a / N) := by rw [hMeq]; field_simp

end counts

end ShadowVariance

