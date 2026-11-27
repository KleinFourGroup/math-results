import ClosureSystems.T1Closure.TheoremD

/-! # T1 closure systems, part: ImplicationsA

Question I.2: case 1 image, case 2 ≤ case 1, Propositions I.8–I.11, Davis' original definition.

Split from the single file Research/T1Closure.lean on 2026-11-14 (scripts/split_t1closure.py); the parts form a linear import chain, and Research/T1Closure.lean keeps the theorem index. -/

open Finset

namespace Davis

/-! ## Case 1 of Theorem I: the exact image (the reformulation behind Question I.2)

Plain-language reading. `EFam a b` = Moore families containing ∅, every {z} with z ≠ a, and {a, b}, but not {a}
(point order exactly b < a; X_n = |EFam a b|). For a family G, `slB' a b G` = {X ∖ {a,b} : X ∈ G, a ∉ X, b ∈ X} is its
b-slice (b removed) and `sl0 a b G` = {X ∈ G : a ∉ X, b ∉ X} its ∅-slice.
Theorem `card_fixed_case1_eq`: the number of T1 systems fixed by τ = (a b) that contain {a, b} equals the number of
G ∈ EFam a b whose b-slice is contained in its ∅-slice. The bijection is Theorem I's map F ↦ {X ∈ F : a ∈ X → b ∈ X}.
So case 1 / X_n, the main part of ρ_n (Question I.2; case 2 is small by Theorem I″), is exactly the fraction of
single-implication families G ∈ E_{a,b} with b-slice ⊆ ∅-slice. -/

section Case1
open Pointwise
variable {α : Type*} [DecidableEq α] [Fintype α]

lemma inter_swap_smul_eq {a b : α} {X : Finset α} (ha : a ∉ X) :
    X ∩ (Equiv.swap a b • X) = X \ {a, b} := by
  ext z
  rw [mem_inter, mem_swap_smul, mem_sdiff, mem_insert, mem_singleton, not_or]
  by_cases hza : z = a
  · rw [hza, Equiv.swap_apply_left]; simp [ha]
  · by_cases hzb : z = b
    · rw [hzb, Equiv.swap_apply_right]; simp [ha]
    · rw [Equiv.swap_apply_of_ne_of_ne hza hzb]; simp [hza, hzb]

lemma glueT_interClosed {a b : α} {A B C : Finset (Finset α)} (hiA : InterClosed A) (hiB : InterClosed B)
    (hBsub : B ⊆ A) (hAC : ∀ X ∈ A, ∀ T ∈ C, X ∩ T ∈ A) (hBC : ∀ Y ∈ B, ∀ T ∈ C, Y ∩ T ∈ B)
    (hiC : InterClosed C) : InterClosed (glueT a b A B C) := by
  have hAB : ∀ X ∈ A, ∀ Y ∈ B, X ∩ Y ∈ A := fun X hX Y hY => hiA X hX Y (hBsub hY)
  have hBA : ∀ X ∈ B, ∀ Y ∈ A, X ∩ Y ∈ A := fun X hX Y hY => hiA X (hBsub hX) Y hY
  have hBB' : ∀ X ∈ B, ∀ Y ∈ B, X ∩ Y ∈ A := fun X hX Y hY => hBsub (hiB X hX Y hY)
  have hCA : ∀ T ∈ C, ∀ X ∈ A, T ∩ X ∈ A := fun T hT X hX => by
    rw [inter_comm]; exact hAC X hX T hT
  have hCB : ∀ T ∈ C, ∀ Y ∈ B, T ∩ Y ∈ B := fun T hT Y hY => by
    rw [inter_comm]; exact hBC Y hY T hT
  intro X hX Y hY
  rw [glueT_mem] at hX hY ⊢
  rw [inter_sdiff_pair]
  simp only [mem_inter]
  rcases hX with ⟨hXa, hXb, hX'⟩ | ⟨hXa, hXb, hX'⟩ | ⟨hXa, hXb, hX'⟩ | ⟨hXa, hXb, hX'⟩ <;>
    rcases hY with ⟨hYa, hYb, hY'⟩ | ⟨hYa, hYb, hY'⟩ | ⟨hYa, hYb, hY'⟩ | ⟨hYa, hYb, hY'⟩
  · exact Or.inl ⟨fun h => hXa h.1, fun h => hXb h.1, hiA _ hX' _ hY'⟩
  · exact Or.inl ⟨fun h => hXa h.1, fun h => hXb h.1, hAB _ hX' _ hY'⟩
  · exact Or.inl ⟨fun h => hXa h.1, fun h => hXb h.1, hAB _ hX' _ hY'⟩
  · exact Or.inl ⟨fun h => hXa h.1, fun h => hXb h.1, hAC _ hX' _ hY'⟩
  · exact Or.inl ⟨fun h => hXa h.1, fun h => hYb h.2, hBA _ hX' _ hY'⟩
  · exact Or.inr (Or.inl ⟨fun h => hXa h.1, ⟨hXb, hYb⟩, hiB _ hX' _ hY'⟩)
  · exact Or.inl ⟨fun h => hXa h.1, fun h => hYb h.2, hBB' _ hX' _ hY'⟩
  · exact Or.inr (Or.inl ⟨fun h => hXa h.1, ⟨hXb, hYb⟩, hBC _ hX' _ hY'⟩)
  · exact Or.inl ⟨fun h => hYa h.2, fun h => hXb h.1, hBA _ hX' _ hY'⟩
  · exact Or.inl ⟨fun h => hYa h.2, fun h => hXb h.1, hBB' _ hX' _ hY'⟩
  · exact Or.inr (Or.inr (Or.inl ⟨⟨hXa, hYa⟩, fun h => hXb h.1, hiB _ hX' _ hY'⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨⟨hXa, hYa⟩, fun h => hXb h.1, hBC _ hX' _ hY'⟩))
  · exact Or.inl ⟨fun h => hYa h.2, fun h => hYb h.2, hCA _ hX' _ hY'⟩
  · exact Or.inr (Or.inl ⟨fun h => hYa h.2, ⟨hXb, hYb⟩, hCB _ hX' _ hY'⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨⟨hXa, hYa⟩, fun h => hYb h.2, hCB _ hX' _ hY'⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨⟨hXa, hYa⟩, ⟨hXb, hYb⟩, hiC _ hX' _ hY'⟩))

lemma glueT_swap (a b : α) (A B C : Finset (Finset α)) :
    Equiv.swap a b • glueT a b A B C = glueT a b A B C := by
  ext X
  rw [← Finset.inv_smul_mem_iff, Equiv.swap_inv, glueT_mem, glueT_mem, swap_smul_mem_leftT,
    swap_smul_mem_rightT, swap_smul_sdiff_pairT]
  tauto

lemma glueT_slices {a b : α} {F : Finset (Finset α)} (hfix : Equiv.swap a b • F = F) :
    glueT a b (sl0 a b F) (slB' a b F) (slAB a b F) = F := by
  have hτ : ∀ X ∈ F, Equiv.swap a b • X ∈ F := by
    intro X hX
    have := (smul_mem_smul_finset_iff (Equiv.swap a b)).2 hX
    rwa [hfix] at this
  ext X
  rw [glueT_mem]
  simp only [sl0, slB', slAB, mem_filter, mem_image]
  constructor
  · rintro (⟨ha, hb, hX, -⟩ | ⟨ha, hb, X', ⟨hX', ha', hb'⟩, hXe⟩ | ⟨ha, hb, X', ⟨hX', ha', hb'⟩, hXe⟩ |
      ⟨ha, hb, X', ⟨hX', ha', hb'⟩, hXe⟩)
    · rwa [sdiff_pair_selfT ha hb] at hX
    · have e := eq_of_sdiff_pairT hXe (iff_of_false ha' ha) (iff_of_true hb' hb)
      exact e ▸ hX'
    · have e := eq_of_sdiff_pairT (X := Equiv.swap a b • X') (Y := X)
        (by rw [swap_smul_sdiff_pairT]; exact hXe)
        (by rw [swap_smul_mem_leftT]; exact iff_of_true hb' ha)
        (by rw [swap_smul_mem_rightT]; exact iff_of_false ha' hb)
      exact e ▸ hτ X' hX'
    · have e := eq_of_sdiff_pairT hXe (iff_of_true ha' ha) (iff_of_true hb' hb)
      exact e ▸ hX'
  · intro hX
    by_cases ha : a ∈ X
    · by_cases hb : b ∈ X
      · exact Or.inr (Or.inr (Or.inr ⟨ha, hb, X, ⟨hX, ha, hb⟩, rfl⟩))
      · refine Or.inr (Or.inr (Or.inl ⟨ha, hb, Equiv.swap a b • X, ⟨hτ X hX, ?_, ?_⟩,
          swap_smul_sdiff_pairT a b X⟩))
        · rw [swap_smul_mem_leftT]; exact hb
        · rw [swap_smul_mem_rightT]; exact ha
    · by_cases hb : b ∈ X
      · exact Or.inr (Or.inl ⟨ha, hb, X, ⟨hX, ha, hb⟩, rfl⟩)
      · refine Or.inl ⟨ha, hb, ?_, ?_, ?_⟩
        · rw [sdiff_pair_selfT ha hb]; exact hX
        · simp
        · simp

/-- **Case 1 of Theorem I, exactly**: #{T1 systems fixed by (a b) containing {a, b}} =
#{G ∈ E_{a,b} : b-slice of G ⊆ ∅-slice of G}. -/
theorem card_fixed_case1_eq (a b : α) (hab : a ≠ b) :
    ((T1Fam α).filter (fun F => Equiv.swap a b • F = F ∧ ({a, b} : Finset α) ∈ F)).card =
      ((EFam a b).filter (fun G => slB' a b G ⊆ sl0 a b G)).card := by
  refine card_nbij' (fun F => F.filter (fun X => a ∈ X → b ∈ X))
    (fun G => glueT a b (sl0 a b G) (slB' a b G) (slAB a b G)) ?_ ?_ ?_ ?_
  · intro F hF
    have hF' := mem_coe.1 hF
    simp only [T1Fam, mem_filter, mem_univ, true_and] at hF'
    obtain ⟨⟨hi, hu, he, hs⟩, hfix, hpair⟩ := hF'
    have hτ : ∀ X ∈ F, Equiv.swap a b • X ∈ F := by
      intro X hX
      have := (smul_mem_smul_finset_iff (Equiv.swap a b)).2 hX
      rwa [hfix] at this
    rw [mem_coe, mem_filter]
    refine ⟨?_, ?_⟩
    · rw [EFam, mem_filter]
      refine ⟨mem_univ _, ?_, mem_filter.2 ⟨hu, fun _ => mem_univ b⟩,
        mem_filter.2 ⟨he, fun h => absurd h (notMem_empty a)⟩, ?_, ?_,
        mem_filter.2 ⟨hpair, fun _ => mem_insert_of_mem (mem_singleton_self b)⟩⟩
      · exact interClosed_filter hi _ (fun X Y hX hY h =>
          mem_inter.2 ⟨hX (mem_inter.1 h).1, hY (mem_inter.1 h).2⟩)
      · intro z hz
        exact mem_filter.2 ⟨hs z, fun h => absurd (mem_singleton.1 h) (Ne.symm hz)⟩
      · intro h
        have := (mem_filter.1 h).2 (mem_singleton_self a)
        exact hab (mem_singleton.1 this).symm
    · intro Y hY
      obtain ⟨X, hX, rfl⟩ := mem_image.1 hY
      have h := mem_filter.1 hX
      have hXF := (mem_filter.1 h.1).1
      have hm : X \ {a, b} ∈ F := inter_swap_smul_eq h.2.1 ▸ hi _ hXF _ (hτ X hXF)
      have hna : a ∉ X \ {a, b} := by simp
      have hnb : b ∉ X \ {a, b} := by simp
      exact mem_filter.2 ⟨mem_filter.2 ⟨hm, fun h' => absurd h' hna⟩, hna, hnb⟩
  · intro G hG
    have hG' := mem_coe.1 hG
    rw [mem_filter, EFam, mem_filter] at hG'
    obtain ⟨⟨-, hi, hu, he, hs, -, hpair⟩, hsub⟩ := hG'
    have hiA : InterClosed (sl0 a b G) := by
      intro X hX Y hY
      have h1 := mem_filter.1 hX; have h2 := mem_filter.1 hY
      exact mem_filter.2 ⟨hi _ h1.1 _ h2.1, fun h => h1.2.1 (mem_inter.1 h).1,
        fun h => h1.2.2 (mem_inter.1 h).1⟩
    have hiB : InterClosed (slB' a b G) := by
      intro Y hY Y' hY'
      obtain ⟨X, hX, rfl⟩ := mem_image.1 hY
      obtain ⟨X', hX', rfl⟩ := mem_image.1 hY'
      have h1 := mem_filter.1 hX; have h2 := mem_filter.1 hX'
      exact mem_image.2 ⟨X ∩ X', mem_filter.2 ⟨hi _ h1.1 _ h2.1, fun h => h1.2.1 (mem_inter.1 h).1,
        mem_inter.2 ⟨h1.2.2, h2.2.2⟩⟩, inter_sdiff_pair X X' a b⟩
    have hiC : InterClosed (slAB a b G) := by
      intro T hT T' hT'
      obtain ⟨X, hX, rfl⟩ := mem_image.1 hT
      obtain ⟨X', hX', rfl⟩ := mem_image.1 hT'
      have h1 := mem_filter.1 hX; have h2 := mem_filter.1 hX'
      exact mem_image.2 ⟨X ∩ X', mem_filter.2 ⟨hi _ h1.1 _ h2.1, mem_inter.2 ⟨h1.2.1, h2.2.1⟩,
        mem_inter.2 ⟨h1.2.2, h2.2.2⟩⟩, inter_sdiff_pair X X' a b⟩
    have hAC : ∀ X ∈ sl0 a b G, ∀ T ∈ slAB a b G, X ∩ T ∈ sl0 a b G := by
      intro X hX T hT
      obtain ⟨X', hX', rfl⟩ := mem_image.1 hT
      have h1 := mem_filter.1 hX; have h2 := mem_filter.1 hX'
      have e : X ∩ (X' \ {a, b}) = X ∩ X' := by
        ext z; simp only [mem_inter, mem_sdiff, mem_insert, mem_singleton]
        constructor
        · rintro ⟨h, h', -⟩; exact ⟨h, h'⟩
        · rintro ⟨h, h'⟩
          refine ⟨h, h', ?_⟩
          rintro (rfl | rfl)
          · exact h1.2.1 h
          · exact h1.2.2 h
      rw [e]
      exact mem_filter.2 ⟨hi _ h1.1 _ h2.1, fun h => h1.2.1 (mem_inter.1 h).1,
        fun h => h1.2.2 (mem_inter.1 h).1⟩
    have hBC : ∀ Y ∈ slB' a b G, ∀ T ∈ slAB a b G, Y ∩ T ∈ slB' a b G := by
      intro Y hY T hT
      obtain ⟨X, hX, rfl⟩ := mem_image.1 hY
      obtain ⟨X', hX', rfl⟩ := mem_image.1 hT
      have h1 := mem_filter.1 hX; have h2 := mem_filter.1 hX'
      rw [← inter_sdiff_pair]
      exact mem_image.2 ⟨X ∩ X', mem_filter.2 ⟨hi _ h1.1 _ h2.1, fun h => h1.2.1 (mem_inter.1 h).1,
        mem_inter.2 ⟨h1.2.2, h2.2.2⟩⟩, rfl⟩
    have heB : (∅ : Finset α) ∈ slB' a b G :=
      mem_image.2 ⟨{b}, mem_filter.2 ⟨hs b hab.symm, fun h => hab (mem_singleton.1 h), mem_singleton_self b⟩,
        sdiff_eq_empty_iff_subset.2 (by simp)⟩
    rw [mem_coe, mem_filter]
    refine ⟨?_, glueT_swap a b _ _ _, ?_⟩
    · simp only [T1Fam, mem_filter, mem_univ, true_and]
      refine ⟨glueT_interClosed hiA hiB hsub hAC hBC hiC, ?_, ?_, ?_⟩
      · rw [glueT_mem]
        exact Or.inr (Or.inr (Or.inr ⟨mem_univ a, mem_univ b,
          mem_image.2 ⟨univ, mem_filter.2 ⟨hu, mem_univ a, mem_univ b⟩, rfl⟩⟩))
      · rw [glueT_mem, empty_sdiff]
        exact Or.inl ⟨notMem_empty a, notMem_empty b, mem_filter.2 ⟨he, notMem_empty a, notMem_empty b⟩⟩
      · intro i
        rw [glueT_mem]
        by_cases hia : i = a
        · rw [hia]
          refine Or.inr (Or.inr (Or.inl ⟨mem_singleton_self a, fun h => hab (mem_singleton.1 h).symm, ?_⟩))
          rw [sdiff_eq_empty_iff_subset.2 (by simp)]; exact heB
        · by_cases hib : i = b
          · rw [hib]
            refine Or.inr (Or.inl ⟨fun h => hab (mem_singleton.1 h), mem_singleton_self b, ?_⟩)
            rw [sdiff_eq_empty_iff_subset.2 (by simp)]; exact heB
          · have hna : a ∉ ({i} : Finset α) := fun h => hia (mem_singleton.1 h).symm
            have hnb : b ∉ ({i} : Finset α) := fun h => hib (mem_singleton.1 h).symm
            refine Or.inl ⟨hna, hnb, ?_⟩
            rw [sdiff_pair_selfT hna hnb]
            exact mem_filter.2 ⟨hs i hia, hna, hnb⟩
    · rw [glueT_mem]
      exact Or.inr (Or.inr (Or.inr ⟨mem_insert_self a _, mem_insert_of_mem (mem_singleton_self b),
        mem_image.2 ⟨{a, b}, mem_filter.2 ⟨hpair, mem_insert_self a _, mem_insert_of_mem (mem_singleton_self b)⟩,
          rfl⟩⟩))
  · intro F hF
    have hF' := mem_coe.1 hF
    simp only [T1Fam, mem_filter, mem_univ, true_and] at hF'
    obtain ⟨-, hfix, -⟩ := hF'
    have e0 : sl0 a b (F.filter (fun X => a ∈ X → b ∈ X)) = sl0 a b F := by
      ext X; simp only [sl0, mem_filter]
      constructor
      · rintro ⟨⟨h, -⟩, ha, hb⟩; exact ⟨h, ha, hb⟩
      · rintro ⟨h, ha, hb⟩; exact ⟨⟨h, fun h' => absurd h' ha⟩, ha, hb⟩
    have eB : slB' a b (F.filter (fun X => a ∈ X → b ∈ X)) = slB' a b F := by
      ext Y; simp only [slB', mem_image, mem_filter]
      constructor
      · rintro ⟨X, ⟨⟨h, -⟩, ha, hb⟩, rfl⟩; exact ⟨X, ⟨h, ha, hb⟩, rfl⟩
      · rintro ⟨X, ⟨h, ha, hb⟩, rfl⟩; exact ⟨X, ⟨⟨h, fun _ => hb⟩, ha, hb⟩, rfl⟩
    have eC : slAB a b (F.filter (fun X => a ∈ X → b ∈ X)) = slAB a b F := by
      ext Y; simp only [slAB, mem_image, mem_filter]
      constructor
      · rintro ⟨X, ⟨⟨h, -⟩, ha, hb⟩, rfl⟩; exact ⟨X, ⟨h, ha, hb⟩, rfl⟩
      · rintro ⟨X, ⟨h, ha, hb⟩, rfl⟩; exact ⟨X, ⟨⟨h, fun _ => hb⟩, ha, hb⟩, rfl⟩
    show glueT a b (sl0 a b (F.filter (fun X => a ∈ X → b ∈ X)))
      (slB' a b (F.filter (fun X => a ∈ X → b ∈ X))) (slAB a b (F.filter (fun X => a ∈ X → b ∈ X))) = F
    rw [e0, eB, eC, glueT_slices hfix]
  · intro G hG
    have hG' := mem_coe.1 hG
    rw [mem_filter, EFam, mem_filter] at hG'
    obtain ⟨⟨-, hi, -, -, -, hna, hpair⟩, -⟩ := hG'
    have himpE : ∀ X ∈ G, a ∈ X → b ∈ X := by
      intro X hX ha
      by_contra hb
      have h1 := hi _ hX _ hpair
      have : X ∩ {a, b} = {a} := by
        ext z; simp only [mem_inter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hz, h | h⟩
          · exact h
          · exact absurd (h ▸ hz) hb
        · intro h; exact ⟨h ▸ ha, Or.inl h⟩
      rw [this] at h1; exact hna h1
    show (glueT a b (sl0 a b G) (slB' a b G) (slAB a b G)).filter (fun X => a ∈ X → b ∈ X) = G
    ext X
    rw [mem_filter, glueT_mem]
    constructor
    · rintro ⟨h | h | h | h, himp⟩
      · rw [sdiff_pair_selfT h.1 h.2.1] at h; exact (mem_filter.1 h.2.2).1
      · obtain ⟨X', hX', hXe⟩ := mem_image.1 h.2.2
        have h' := mem_filter.1 hX'
        have e := eq_of_sdiff_pairT hXe (iff_of_false h'.2.1 h.1) (iff_of_true h'.2.2 h.2.1)
        exact e ▸ h'.1
      · exact absurd (himp h.1) h.2.1
      · obtain ⟨X', hX', hXe⟩ := mem_image.1 h.2.2
        have h' := mem_filter.1 hX'
        have e := eq_of_sdiff_pairT hXe (iff_of_true h'.2.1 h.1) (iff_of_true h'.2.2 h.2.1)
        exact e ▸ h'.1
    · intro hX
      have himp := himpE X hX
      refine ⟨?_, himp⟩
      by_cases ha : a ∈ X
      · have hb := himp ha
        exact Or.inr (Or.inr (Or.inr ⟨ha, hb, mem_image.2 ⟨X, mem_filter.2 ⟨hX, ha, hb⟩, rfl⟩⟩))
      · by_cases hb : b ∈ X
        · exact Or.inr (Or.inl ⟨ha, hb, mem_image.2 ⟨X, mem_filter.2 ⟨hX, ha, hb⟩, rfl⟩⟩)
        · refine Or.inl ⟨ha, hb, ?_⟩
          rw [sdiff_pair_selfT ha hb]; exact mem_filter.2 ⟨hX, ha, hb⟩

end Case1


/-! ## Case 2 is at most case 1, so ρ_n is pinned between ½·Pr[S] and Pr[S] (Question I.2, unconditional form)

Plain-language reading. `card_fixed_case2_le`: the τ-fixed T1 systems not containing {a, b} are at most as many as
those containing it (F ↦ F ∪ {{a, b}} is injective and stays a τ-fixed T1 system, since {a,b} ∩ X ∈ {∅, {a}, {b},
{a,b}}). `card_fixed_swap_bracket`: with S(G) = "b-slice of G ⊆ ∅-slice of G" for G ∈ EFam a b,
  #{G ∈ E_{a,b} : S(G)} ≤ Fix(τ) ≤ 2·#{G ∈ E_{a,b} : S(G)}.
Dividing by 2·X_n: ½·Pr[S] ≤ ρ_n ≤ Pr[S] for a uniformly random G ∈ E_{a,b}; so ρ_n → 0 iff Pr[S] → 0, with no
appeal to Alekseev. -/

section Case2
open Pointwise
variable {α : Type*} [DecidableEq α] [Fintype α]

theorem card_fixed_case2_le (a b : α) (hab : a ≠ b) :
    ((T1Fam α).filter (fun F => Equiv.swap a b • F = F ∧ ({a, b} : Finset α) ∉ F)).card ≤
      ((T1Fam α).filter (fun F => Equiv.swap a b • F = F ∧ ({a, b} : Finset α) ∈ F)).card := by
  have hp : Equiv.swap a b • ({a, b} : Finset α) = {a, b} := by
    ext z
    rw [mem_swap_smul]
    simp only [mem_insert, mem_singleton]
    by_cases hza : z = a
    · rw [hza, Equiv.swap_apply_left]; simp
    · by_cases hzb : z = b
      · rw [hzb, Equiv.swap_apply_right]; simp
      · rw [Equiv.swap_apply_of_ne_of_ne hza hzb]
  refine card_le_card_of_injOn (fun F => insert ({a, b} : Finset α) F) ?_ ?_
  · intro F hF
    have hF' := mem_coe.1 hF
    simp only [T1Fam, mem_filter, mem_univ, true_and] at hF'
    obtain ⟨⟨hi, hu, he, hs⟩, hfix, -⟩ := hF'
    rw [mem_coe]
    simp only [T1Fam, mem_filter, mem_univ, true_and]
    refine ⟨⟨?_, mem_insert_of_mem hu, mem_insert_of_mem he, fun i => mem_insert_of_mem (hs i)⟩, ?_,
      mem_insert_self _ _⟩
    · refine interClosed_insert hi ?_
      intro X _
      by_cases ha : a ∈ X
      · by_cases hb : b ∈ X
        · have : ({a, b} : Finset α) ∩ X = {a, b} :=
            inter_eq_left.2 (insert_subset ha (singleton_subset_iff.2 hb))
          rw [this]; exact mem_insert_self _ _
        · have : ({a, b} : Finset α) ∩ X = {a} := by
            ext z; simp only [mem_inter, mem_insert, mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, h⟩
              · rfl
              · exact absurd h hb
            · rintro rfl; exact ⟨Or.inl rfl, ha⟩
          rw [this]; exact mem_insert_of_mem (hs a)
      · by_cases hb : b ∈ X
        · have : ({a, b} : Finset α) ∩ X = {b} := by
            ext z; simp only [mem_inter, mem_insert, mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, h⟩
              · exact absurd h ha
              · rfl
            · rintro rfl; exact ⟨Or.inr rfl, hb⟩
          rw [this]; exact mem_insert_of_mem (hs b)
        · have : ({a, b} : Finset α) ∩ X = ∅ := by
            ext z; simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false, not_and]
            rintro (rfl | rfl)
            · exact ha
            · exact hb
          rw [this]; exact mem_insert_of_mem he
    · rw [smul_finset_insert, hp, hfix]
  · intro F hF F' hF' h
    have h1 := mem_coe.1 hF
    have h2 := mem_coe.1 hF'
    simp only [T1Fam, mem_filter, mem_univ, true_and] at h1 h2
    have h : insert ({a, b} : Finset α) F = insert ({a, b} : Finset α) F' := h
    calc F = (insert ({a, b} : Finset α) F).erase {a, b} := (erase_insert h1.2.2).symm
      _ = (insert ({a, b} : Finset α) F').erase {a, b} := by rw [h]
      _ = F' := erase_insert h2.2.2

/-- **ρ_n bracket**: #{G ∈ E_{a,b} : b-slice ⊆ ∅-slice} ≤ Fix(τ) ≤ 2·#{G ∈ E_{a,b} : b-slice ⊆ ∅-slice}. -/
theorem card_fixed_swap_bracket (a b : α) (hab : a ≠ b) :
    ((EFam a b).filter (fun G => slB' a b G ⊆ sl0 a b G)).card ≤
        ((T1Fam α).filter (fun F => Equiv.swap a b • F = F)).card ∧
      ((T1Fam α).filter (fun F => Equiv.swap a b • F = F)).card ≤
        2 * ((EFam a b).filter (fun G => slB' a b G ⊆ sl0 a b G)).card := by
  have hsub1 : (T1Fam α).filter (fun F => Equiv.swap a b • F = F ∧ ({a, b} : Finset α) ∈ F) ⊆
      (T1Fam α).filter (fun F => Equiv.swap a b • F = F) := by
    intro F hF
    rw [mem_filter] at hF ⊢
    exact ⟨hF.1, hF.2.1⟩
  have hsub2 : (T1Fam α).filter (fun F => Equiv.swap a b • F = F) ⊆
      (T1Fam α).filter (fun F => Equiv.swap a b • F = F ∧ ({a, b} : Finset α) ∈ F) ∪
        (T1Fam α).filter (fun F => Equiv.swap a b • F = F ∧ ({a, b} : Finset α) ∉ F) := by
    intro F hF
    rw [mem_filter] at hF
    rw [mem_union, mem_filter, mem_filter]
    by_cases h : ({a, b} : Finset α) ∈ F
    · exact Or.inl ⟨hF.1, hF.2, h⟩
    · exact Or.inr ⟨hF.1, hF.2, h⟩
  have h1 := card_fixed_case1_eq a b hab
  have h2 := card_fixed_case2_le a b hab
  have h3 := card_le_card hsub1
  have h4 := (card_le_card hsub2).trans (card_union_le _ _)
  constructor <;> omega

end Case2


/-! ## Proposition I.8 (free members): Σ_{G ∈ E_ab, S(G)} 2^{|M(G)|} ≤ X_n

Plain-language reading. For a family G, `freeM a b G` = members Y of the b-slice of G (`slB'`) with |Y| ≥ 2 that are
maximal in the ∅-slice (`sl0`): every X in the ∅-slice with Y ⊆ X equals Y. `card_free_moves_le`: the sum of
2^{|freeM a b G|} over the G ∈ EFam a b with b-slice ⊆ ∅-slice is at most |EFam a b|. Proof: (G, T) ↦ G ∖ T, for
T ⊆ freeM a b G, is an injection into EFam a b. Consequence: Pr[S]·E[2^{|M|} | S] ≤ 1. -/

section FreeMoves
variable {α : Type*} [DecidableEq α] [Fintype α]

/-- Free members: b-slice members of size ≥ 2 that are maximal in the ∅-slice. -/
def freeM (a b : α) (G : Finset (Finset α)) : Finset (Finset α) :=
  (slB' a b G).filter (fun Y => 2 ≤ Y.card ∧ ∀ X ∈ sl0 a b G, Y ⊆ X → X = Y)

/-- **Proposition I.8.** -/
theorem card_free_moves_le (a b : α) :
    ∑ G ∈ (EFam a b).filter (fun G => slB' a b G ⊆ sl0 a b G), 2 ^ (freeM a b G).card ≤ (EFam a b).card := by
  have key : ∀ G ∈ (EFam a b).filter (fun G => slB' a b G ⊆ sl0 a b G), ∀ T ⊆ freeM a b G,
      G \ T ∈ EFam a b ∧ slB' a b (G \ T) \ (G \ T) = T ∧ (G \ T) ∪ T = G := by
    intro G hG T hT
    rw [mem_filter, EFam, mem_filter] at hG
    obtain ⟨⟨-, hi, hu, he, hs, hna, hpair⟩, hsub⟩ := hG
    have himpE : ∀ X ∈ G, a ∈ X → b ∈ X := by
      intro X hX ha
      by_contra hb
      have h1 := hi _ hX _ hpair
      have : X ∩ {a, b} = {a} := by
        ext z; simp only [mem_inter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hz, h | h⟩
          · exact h
          · exact absurd (h ▸ hz) hb
        · intro h; exact ⟨h ▸ ha, Or.inl h⟩
      rw [this] at h1; exact hna h1
    have hT' : ∀ Y ∈ T, a ∉ Y ∧ b ∉ Y ∧ 2 ≤ Y.card ∧ (∀ X ∈ sl0 a b G, Y ⊆ X → X = Y) := by
      intro Y hY
      have h1 := mem_filter.1 (hT hY)
      obtain ⟨Z, -, hZ⟩ := mem_image.1 h1.1
      refine ⟨?_, ?_, h1.2.1, h1.2.2⟩
      · rw [← hZ]; simp
      · rw [← hZ]; simp
    have hTG : T ⊆ G := fun Y hY => (mem_filter.1 (hsub (mem_filter.1 (hT hY)).1)).1
    have hB : slB' a b (G \ T) = slB' a b G := by
      ext Y; simp only [slB', mem_image, mem_filter, mem_sdiff]
      constructor
      · rintro ⟨X, ⟨⟨hX, -⟩, ha, hb⟩, rfl⟩; exact ⟨X, ⟨hX, ha, hb⟩, rfl⟩
      · rintro ⟨X, ⟨hX, ha, hb⟩, rfl⟩; exact ⟨X, ⟨⟨hX, fun h => (hT' X h).2.1 hb⟩, ha, hb⟩, rfl⟩
    refine ⟨?_, ?_, sdiff_union_of_subset hTG⟩
    · rw [EFam, mem_filter]
      refine ⟨mem_univ _, ?_, mem_sdiff.2 ⟨hu, fun h => (hT' _ h).1 (mem_univ a)⟩,
        mem_sdiff.2 ⟨he, fun h => by have := (hT' _ h).2.2.1; simp at this⟩,
        fun z hz => mem_sdiff.2 ⟨hs z hz, fun h => by have := (hT' _ h).2.2.1; simp at this⟩,
        fun h => hna (mem_sdiff.1 h).1,
        mem_sdiff.2 ⟨hpair, fun h => (hT' _ h).1 (mem_insert_self a _)⟩⟩
      intro X hX X' hX'
      rw [mem_sdiff] at hX hX' ⊢
      refine ⟨hi _ hX.1 _ hX'.1, fun hm => ?_⟩
      obtain ⟨-, hb, -, hmax⟩ := hT' _ hm
      by_cases hbX : b ∈ X
      · have hbX' : b ∉ X' := fun h => hb (mem_inter.2 ⟨hbX, h⟩)
        have haX' : a ∉ X' := fun h => hbX' (himpE X' hX'.1 h)
        have e := hmax X' (mem_filter.2 ⟨hX'.1, haX', hbX'⟩) inter_subset_right
        exact hX'.2 (by rw [e]; exact hm)
      · have haX : a ∉ X := fun h => hbX (himpE X hX.1 h)
        have e := hmax X (mem_filter.2 ⟨hX.1, haX, hbX⟩) inter_subset_left
        exact hX.2 (by rw [e]; exact hm)
    · rw [hB]
      ext Y
      rw [mem_sdiff, mem_sdiff]
      constructor
      · rintro ⟨hY, hn⟩
        by_contra hYT
        exact hn ⟨(mem_filter.1 (hsub hY)).1, hYT⟩
      · intro hY
        exact ⟨(mem_filter.1 (hT hY)).1, fun h => h.2 hY⟩
  have hsum : ∑ G ∈ (EFam a b).filter (fun G => slB' a b G ⊆ sl0 a b G), 2 ^ (freeM a b G).card =
      (((EFam a b).filter (fun G => slB' a b G ⊆ sl0 a b G)).sigma (fun G => (freeM a b G).powerset)).card := by
    rw [card_sigma]
    exact sum_congr rfl (fun G _ => (card_powerset _).symm)
  rw [hsum]
  refine card_le_card_of_injOn (fun p => p.1 \ p.2) ?_ ?_
  · rintro ⟨G, T⟩ hp
    rw [mem_coe, mem_sigma] at hp
    exact mem_coe.2 (key G hp.1 T (mem_powerset.1 hp.2)).1
  · rintro ⟨G, T⟩ hp ⟨G', T'⟩ hq h
    rw [mem_coe, mem_sigma] at hp hq
    have h' : G \ T = G' \ T' := h
    obtain ⟨-, hT1, hU1⟩ := key G hp.1 T (mem_powerset.1 hp.2)
    obtain ⟨-, hT2, hU2⟩ := key G' hq.1 T' (mem_powerset.1 hq.2)
    have eT : T = T' := by rw [← hT1, ← hT2, h']
    have eG : G = G' := by rw [← hU1, ← hU2, h', eT]
    subst eG; subst eT; rfl

end FreeMoves


/-! ## Proposition I.9 (move (ii)): Σ_{G ∈ E_ab, S(G)} (1 + |A2(G)|) ≤ X_n

Plain-language reading. `addB a b G` = sets Z ⊆ O = α ∖ {a, b} that are not in the ∅-slice of G and such that
G ∪ {Z ∪ {b}} is still in EFam a b (a new member of the b-slice). `card_add_moves_le` (a ≠ b): summing
1 + |addB a b G| over the G ∈ EFam a b with b-slice ⊆ ∅-slice gives at most |EFam a b|. Proof: (G, Z) ↦ G ∪ {Z ∪ {b}}
is injective (Z is the only member of b-slice ∖ ∅-slice of the image) and lands outside S. -/

section AddMoves
variable {α : Type*} [DecidableEq α] [Fintype α]

/-- Admissible new b-slice members. -/
def addB (a b : α) (G : Finset (Finset α)) : Finset (Finset α) :=
  (univ \ {a, b}).powerset.filter (fun Z => Z ∉ sl0 a b G ∧ insert (insert b Z) G ∈ EFam a b)

/-- **Proposition I.9.** -/
theorem card_add_moves_le (a b : α) (hab : a ≠ b) :
    ∑ G ∈ (EFam a b).filter (fun G => slB' a b G ⊆ sl0 a b G), (1 + (addB a b G).card) ≤ (EFam a b).card := by
  set SG := (EFam a b).filter (fun G => slB' a b G ⊆ sl0 a b G) with hSG
  set T := SG.sigma (fun G => addB a b G) with hT
  have hsum : ∑ G ∈ SG, (1 + (addB a b G).card) = SG.card + T.card := by
    rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, hT, card_sigma]
  have key : ∀ G ∈ SG, ∀ Z ∈ addB a b G,
      insert (insert b Z) G ∈ EFam a b ∧
      ¬ (slB' a b (insert (insert b Z) G) ⊆ sl0 a b (insert (insert b Z) G)) ∧
      slB' a b (insert (insert b Z) G) \ sl0 a b (insert (insert b Z) G) = {Z} ∧
      (insert (insert b Z) G).erase (insert b Z) = G := by
    intro G hG Z hZ
    rw [hSG, mem_filter] at hG
    obtain ⟨-, hsub⟩ := hG
    rw [addB, mem_filter, mem_powerset] at hZ
    obtain ⟨hZO, hZ0, hmem⟩ := hZ
    obtain ⟨haZ, hbZ⟩ := sub_O_iff.1 hZO
    have hbZ' : b ∈ insert b Z := mem_insert_self b Z
    have haZ' : a ∉ insert b Z := by rw [mem_insert, not_or]; exact ⟨hab, haZ⟩
    have hZeq : insert b Z \ {a, b} = Z := insert_sdiff_pairT haZ hbZ
    have hs0 : sl0 a b (insert (insert b Z) G) = sl0 a b G := by
      ext X; simp only [sl0, mem_filter, mem_insert]
      constructor
      · rintro ⟨hX | h, ha, hb⟩
        · exact absurd (hX ▸ hbZ') hb
        · exact ⟨h, ha, hb⟩
      · rintro ⟨h, ha, hb⟩; exact ⟨Or.inr h, ha, hb⟩
    have hsB : slB' a b (insert (insert b Z) G) = insert Z (slB' a b G) := by
      ext Y; simp only [slB', mem_image, mem_filter, mem_insert]
      constructor
      · rintro ⟨X, ⟨hX | h, ha, hb⟩, hY⟩
        · left; rw [← hY, hX]; exact hZeq
        · right; exact ⟨X, ⟨h, ha, hb⟩, hY⟩
      · rintro (h | ⟨X, ⟨h, ha, hb⟩, hY⟩)
        · rw [h]; exact ⟨insert b Z, ⟨Or.inl rfl, haZ', hbZ'⟩, hZeq⟩
        · exact ⟨X, ⟨Or.inr h, ha, hb⟩, hY⟩
    have hdiff : slB' a b (insert (insert b Z) G) \ sl0 a b (insert (insert b Z) G) = {Z} := by
      rw [hs0, hsB]
      ext Y; simp only [mem_sdiff, mem_insert, mem_singleton]
      constructor
      · rintro ⟨h | h, hn⟩
        · exact h
        · exact absurd (hsub h) hn
      · intro h; rw [h]; exact ⟨Or.inl rfl, hZ0⟩
    have hnot : insert b Z ∉ G := by
      intro h
      apply hZ0
      exact hsub (mem_image.2 ⟨insert b Z, mem_filter.2 ⟨h, haZ', hbZ'⟩, hZeq⟩)
    refine ⟨hmem, fun h => ?_, hdiff, erase_insert hnot⟩
    have hZd : Z ∈ slB' a b (insert (insert b Z) G) \ sl0 a b (insert (insert b Z) G) := by
      rw [hdiff]; exact mem_singleton_self Z
    exact (mem_sdiff.1 hZd).2 (h (mem_sdiff.1 hZd).1)
  have hdisj : Disjoint SG (T.image (fun p => insert (insert b p.2) p.1)) := by
    rw [disjoint_left]
    intro G' hG' hG'img
    obtain ⟨⟨G, Z⟩, hp, hGe⟩ := mem_image.1 hG'img
    rw [hT, mem_sigma] at hp
    have k := key G hp.1 Z hp.2
    rw [← hGe, hSG, mem_filter] at hG'
    exact k.2.1 hG'.2
  have hinj : Set.InjOn (fun p : (Σ _ : Finset (Finset α), Finset α) => insert (insert b p.2) p.1) T := by
    rintro ⟨G, Z⟩ hp ⟨G', Z'⟩ hq h
    rw [mem_coe, hT, mem_sigma] at hp hq
    have h' : insert (insert b Z) G = insert (insert b Z') G' := h
    have k1 := key G hp.1 Z hp.2
    have k2 := key G' hq.1 Z' hq.2
    have eZ : Z = Z' := by
      have e1 := k1.2.2.1
      have e2 := k2.2.2.1
      rw [h'] at e1
      rw [e1] at e2
      exact singleton_injective e2
    subst eZ
    have eG : G = G' := by rw [← k1.2.2.2, ← k2.2.2.2, h']
    subst eG
    rfl
  have hsubE : SG ∪ T.image (fun p => insert (insert b p.2) p.1) ⊆ EFam a b := by
    intro G hG
    rcases mem_union.1 hG with h | h
    · rw [hSG] at h; exact (mem_filter.1 h).1
    · obtain ⟨⟨G0, Z⟩, hp, hGe⟩ := mem_image.1 h
      rw [hT, mem_sigma] at hp
      rw [← hGe]
      exact (key G0 hp.1 Z hp.2).1
  calc ∑ G ∈ SG, (1 + (addB a b G).card) = SG.card + T.card := hsum
    _ = SG.card + (T.image (fun p => insert (insert b p.2) p.1)).card := by rw [card_image_of_injOn hinj]
    _ = (SG ∪ T.image (fun p => insert (insert b p.2) p.1)).card := (card_union_of_disjoint hdisj).symm
    _ ≤ (EFam a b).card := card_le_card hsubE

end AddMoves


/-! ## Proposition I.10 (families containing the co-pair O = α ∖ {a, b})

Plain-language reading. For G ∈ EFam a b with O = `univ \ {a, b}` ∈ G:
* `copair_forces_S`: the b-slice of G is contained in its ∅-slice (S holds), and `addB a b G = ∅` (no move (ii));
* `card_copair_le` (a ≠ b, |α| ≥ 4): #{G ∈ EFam a b : O ∈ G} ≤ #{G ∈ EFam a b : O ∉ G}, via G ↦ G ∖ {O};
  so Pr[O ∈ G] ≤ ½ for a uniformly random G ∈ E_{a,b}. -/

section Copair
variable {α : Type*} [DecidableEq α] [Fintype α]

/-- Families in `EFam a b` satisfy `a → b`. -/
lemma imp_of_mem_EFam {a b : α} {G : Finset (Finset α)} (hG : G ∈ EFam a b) :
    ∀ X ∈ G, a ∈ X → b ∈ X := by
  rw [EFam, mem_filter] at hG
  obtain ⟨-, hi, -, -, -, hna, hpair⟩ := hG
  intro X hX ha
  by_contra hb
  have h1 := hi _ hX _ hpair
  have : X ∩ {a, b} = {a} := by
    ext z; simp only [mem_inter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hz, h | h⟩
      · exact h
      · exact absurd (h ▸ hz) hb
    · intro h; exact ⟨h ▸ ha, Or.inl h⟩
  rw [this] at h1; exact hna h1

/-- **Proposition I.10 (1)–(2).** -/
theorem copair_forces_S {a b : α} (hab : a ≠ b) {G : Finset (Finset α)} (hG : G ∈ EFam a b)
    (hO : univ \ {a, b} ∈ G) : slB' a b G ⊆ sl0 a b G ∧ addB a b G = ∅ := by
  have hG' := hG
  rw [EFam, mem_filter] at hG'
  obtain ⟨-, hi, -, -, -, -, -⟩ := hG'
  constructor
  · intro Y hY
    obtain ⟨X, hX, rfl⟩ := mem_image.1 hY
    have h := mem_filter.1 hX
    have e : (univ \ {a, b}) ∩ X = X \ {a, b} := by
      ext z; simp only [mem_inter, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton]; tauto
    have hm : X \ {a, b} ∈ G := e ▸ hi _ hO _ h.1
    have hna : a ∉ X \ {a, b} := by simp
    have hnb : b ∉ X \ {a, b} := by simp
    exact mem_filter.2 ⟨hm, hna, hnb⟩
  · rw [eq_empty_iff_forall_notMem]
    intro Z hZ
    rw [addB, mem_filter, mem_powerset] at hZ
    obtain ⟨hZO, hZ0, hmem⟩ := hZ
    obtain ⟨haZ, hbZ⟩ := sub_O_iff.1 hZO
    rw [EFam, mem_filter] at hmem
    obtain ⟨-, hi', -⟩ := hmem
    have h1 := hi' _ (mem_insert_of_mem hO) _ (mem_insert_self _ _)
    have e : (univ \ {a, b}) ∩ insert b Z = Z := by
      ext z; simp only [mem_inter, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hn, h⟩
        rcases h with h | h
        · exact absurd (Or.inr h) hn
        · exact h
      · intro h
        refine ⟨fun h' => ?_, Or.inr h⟩
        rcases h' with e | e
        · exact haZ (e ▸ h)
        · exact hbZ (e ▸ h)
    rw [e] at h1
    rcases mem_insert.1 h1 with h | h
    · have hbZ2 : b ∈ Z := by rw [h]; exact mem_insert_self b Z
      exact hbZ hbZ2
    · exact hZ0 (mem_filter.2 ⟨h, haZ, hbZ⟩)

/-- **Proposition I.10 (4)**: at most half of E_{a,b} contains the co-pair. -/
theorem card_copair_le (a b : α) (hab : a ≠ b) (hn : 4 ≤ Fintype.card α) :
    ((EFam a b).filter (fun G => univ \ {a, b} ∈ G)).card ≤
      ((EFam a b).filter (fun G => univ \ {a, b} ∉ G)).card := by
  have hOc : (univ \ {a, b} : Finset α).card = Fintype.card α - 2 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, card_pair hab]
  have hO2 : 2 ≤ (univ \ {a, b} : Finset α).card := by omega
  have haO : a ∉ (univ \ {a, b} : Finset α) := by simp
  have hbO : b ∉ (univ \ {a, b} : Finset α) := by simp
  refine card_le_card_of_injOn (fun G => G.erase (univ \ {a, b})) ?_ ?_
  · intro G hG
    have hG' := mem_coe.1 hG
    rw [mem_filter] at hG'
    have himpE := imp_of_mem_EFam hG'.1
    have hE := hG'.1
    rw [EFam, mem_filter] at hE
    obtain ⟨-, hi, hu, he, hs, hna, hpair⟩ := hE
    rw [mem_coe, mem_filter, EFam, mem_filter]
    refine ⟨⟨mem_univ _, ?_, ?_, ?_, ?_, fun h => hna (mem_erase.1 h).2, ?_⟩, notMem_erase _ _⟩
    · intro X hX Y hY
      rw [mem_erase] at hX hY ⊢
      refine ⟨fun h => ?_, hi _ hX.2 _ hY.2⟩
      have hXO : univ \ {a, b} ⊆ X := h ▸ inter_subset_left
      have hYO : univ \ {a, b} ⊆ Y := h ▸ inter_subset_right
      have hb_of : ∀ W ∈ G, W ≠ univ \ {a, b} → univ \ {a, b} ⊆ W → b ∈ W := by
        intro W hW hne hsub
        by_contra hb
        have ha : a ∉ W := fun ha => hb (himpE W hW ha)
        apply hne
        refine le_antisymm (fun z hz => ?_) hsub
        rw [mem_sdiff, mem_insert, mem_singleton]
        refine ⟨mem_univ z, fun h' => ?_⟩
        rcases h' with e | e
        · exact ha (e ▸ hz)
        · exact hb (e ▸ hz)
      have hbXY : b ∈ X ∩ Y := mem_inter.2 ⟨hb_of X hX.2 hX.1 hXO, hb_of Y hY.2 hY.1 hYO⟩
      rw [h] at hbXY
      exact hbO hbXY
    · refine mem_erase.2 ⟨fun h => haO (h ▸ mem_univ a), hu⟩
    · refine mem_erase.2 ⟨fun h => ?_, he⟩
      rw [← h, card_empty] at hO2
      omega
    · intro z hz
      refine mem_erase.2 ⟨fun h => ?_, hs z hz⟩
      rw [← h, card_singleton] at hO2
      omega
    · exact mem_erase.2 ⟨fun h => haO (h ▸ mem_insert_self a {b}), hpair⟩
  · intro G hG G' hG' h
    have h1 := (mem_filter.1 (mem_coe.1 hG)).2
    have h2 := (mem_filter.1 (mem_coe.1 hG')).2
    have h' : G.erase (univ \ {a, b}) = G'.erase (univ \ {a, b}) := h
    rw [← insert_erase h1, ← insert_erase h2, h']

end Copair


/-! ## Davis' original definition (the equivalence proved on paper by Ignatov)

Davis (arXiv:1311.6664, §1): for sets `X₁, …, X_k` ("proper": no `X_i ⊆ X_j` for `i ≠ j`) let `𝕄_S = ⋃_{i ∈ S} X_i`;
the lattice `L(𝕄)` on `2^[k]` is the relation `S ≤ T :⟺ 𝕄_S ⊆ 𝕄_T`, and two such relations are equivalent if a
permutation `σ` of `[k]` satisfies `σ(S) ≤' σ(T) ↔ S ≤ T`. A235604(k) counts the classes. Here we prove that this
count is `a k`, the number of `S_k`-orbits of T1 closure systems (Ignatov, arXiv:2209.12256, proved this on paper).

Plain-language reading of the definitions below:
* `davisRel X S T` : `⋃_{i∈S} X i ⊆ ⋃_{i∈T} X i` — Davis' `S ≤ T` for the family `X : α → Set β`.
* `DProper X` : every `X i` is nonempty and no `X i` is contained in a different `X j`. The nonemptiness clause is
  automatic when `α` has at least 2 elements (`dProper_iff`); for `k = 1` it is what makes Davis' count 1 (with
  `X₁ = ∅` allowed, the relation in which `{1} ≤ ∅` would be a second class).
* `DavisLat α` : the set of all relations `davisRel X` on `Finset α`, over all proper `X : α → Set β` and all
  universes `β : Type`.
* `davisSetoid α` : Davis' equivalence on `DavisLat α`: `R ≈ R'` iff `∃ σ, ∀ S T, R' (σ S) (σ T) ↔ R S T`.
* `davisCount n` : number of equivalence classes for `α = Fin n` — Davis' count, i.e. A235604(n).
* `relOf F S T` : every member of `F` containing `T` contains `S` (i.e. `S ⊆ cl_F T`).
Main theorem `davisCount_eq_a : davisCount n = a n` for every `n` (including `n = 0, 1`). -/

section davisEquiv
open Pointwise
variable {α : Type} [DecidableEq α] [Fintype α]

/-- Davis' relation `S ≤ T` iff `𝕄_S ⊆ 𝕄_T`. -/
def davisRel {β : Type} (X : α → Set β) (S T : Finset α) : Prop :=
  (⋃ i ∈ S, X i) ⊆ ⋃ i ∈ T, X i

/-- Davis' "proper" (no `X i ⊆ X j`, `i ≠ j`), with nonempty sets. -/
def DProper {β : Type} (X : α → Set β) : Prop :=
  (∀ i, (X i).Nonempty) ∧ ∀ i j, i ≠ j → ¬ X i ⊆ X j

/-- With at least two indices, nonemptiness follows from properness. -/
lemma dProper_iff {β : Type} (X : α → Set β) (h2 : 2 ≤ Fintype.card α) :
    DProper X ↔ ∀ i j, i ≠ j → ¬ X i ⊆ X j := by
  refine ⟨fun h => h.2, fun h => ⟨fun i => ?_, h⟩⟩
  obtain ⟨j, hj⟩ : ∃ j, j ≠ i := by
    by_contra hc
    simp only [ne_eq, not_exists, not_not] at hc
    have : Fintype.card α ≤ 1 := Fintype.card_le_one_iff.2 (fun x y => (hc x).trans (hc y).symm)
    omega
  by_contra he
  rw [Set.not_nonempty_iff_eq_empty] at he
  exact h i j (Ne.symm hj) (by rw [he]; exact Set.empty_subset _)

variable (α) in
/-- All Davis lattices on `2^α`. -/
def DavisLat : Set (Finset α → Finset α → Prop) :=
  {R | ∃ (β : Type) (X : α → Set β), DProper X ∧ davisRel X = R}

variable (α) in
/-- Davis' equivalence of lattices: some permutation carries one onto the other. -/
def davisSetoid : Setoid (DavisLat α) where
  r R R' := ∃ σ : Equiv.Perm α, ∀ S T : Finset α, R'.1 (σ • S) (σ • T) ↔ R.1 S T
  iseqv := by
    refine ⟨fun R => ⟨1, fun S T => by simp only [one_smul]⟩, ?_, ?_⟩
    · rintro R R' ⟨σ, h⟩
      exact ⟨σ⁻¹, fun S T => by rw [← h (σ⁻¹ • S) (σ⁻¹ • T), smul_inv_smul, smul_inv_smul]⟩
    · rintro R R' R'' ⟨σ, h⟩ ⟨τ, h'⟩
      exact ⟨τ * σ, fun S T => by rw [mul_smul, mul_smul, h', h]⟩

/-- Davis' count: the number of equivalence classes of lattices of subsets of `2^[n]` (OEIS A235604). -/
noncomputable def davisCount (n : ℕ) : ℕ := Nat.card (Quotient (davisSetoid (Fin n)))

/-- The relation of a closure system: `S ≤ T` iff every member containing `T` contains `S`. -/
def relOf (F : Finset (Finset α)) (S T : Finset α) : Prop := ∀ C ∈ F, T ⊆ C → S ⊆ C

/-- Realization: for a T1 system `F`, the sets `X i = {C ∈ F : i ∉ C}` are proper and give `relOf F`. -/
lemma relOf_mem_davisLat {F : Finset (Finset α)} (hF : IsT1 F) : relOf F ∈ DavisLat α := by
  refine ⟨Finset α, fun i => {C | C ∈ F ∧ i ∉ C},
    ⟨fun i => ⟨∅, hF.2.2.1, Finset.notMem_empty i⟩, ?_⟩, ?_⟩
  · intro i j hij hsub
    have hj : ({j} : Finset α) ∈ {C : Finset α | C ∈ F ∧ i ∉ C} :=
      ⟨hF.2.2.2 j, by rw [Finset.mem_singleton]; exact hij⟩
    exact (hsub hj).2 (Finset.mem_singleton_self j)
  · funext S T
    apply propext
    unfold davisRel relOf
    constructor
    · intro h C hC hTC i hiS
      by_contra hiC
      have hx : C ∈ ⋃ i ∈ S, {C : Finset α | C ∈ F ∧ i ∉ C} := Set.mem_iUnion₂.2 ⟨i, hiS, hC, hiC⟩
      obtain ⟨j, hjT, -, hjC⟩ := Set.mem_iUnion₂.1 (h hx)
      exact hjC (hTC hjT)
    · intro h x hx
      obtain ⟨i, hiS, hC, hiC⟩ := Set.mem_iUnion₂.1 hx
      by_contra hxT
      apply hiC
      refine h x hC ?_ hiS
      intro j hjT
      by_contra hjx
      exact hxT (Set.mem_iUnion₂.2 ⟨j, hjT, hC, hjx⟩)

lemma union_mono {β : Type} (X : α → Set β) {C D : Finset α} (h : C ⊆ D) :
    (⋃ j ∈ C, X j) ⊆ ⋃ j ∈ D, X j :=
  Set.iUnion₂_subset (fun j hj => Set.subset_iUnion₂_of_subset j (h hj) (le_refl _))

open Classical in
/-- The closed sets of the closure operator of `X`: `C` is closed iff `X i ⊆ 𝕄_C` implies `i ∈ C`. -/
noncomputable def closedOf {β : Type} (X : α → Set β) : Finset (Finset α) :=
  univ.filter (fun C => ∀ i, X i ⊆ (⋃ j ∈ C, X j) → i ∈ C)

open Classical in
/-- The closure `cl T = {i : X i ⊆ 𝕄_T}`. -/
noncomputable def clOf {β : Type} (X : α → Set β) (T : Finset α) : Finset α :=
  univ.filter (fun i => X i ⊆ ⋃ j ∈ T, X j)

lemma mem_closedOf {β : Type} {X : α → Set β} {C : Finset α} :
    C ∈ closedOf X ↔ ∀ i, X i ⊆ (⋃ j ∈ C, X j) → i ∈ C := by
  classical
  simp only [closedOf, Finset.mem_filter, Finset.mem_univ, true_and]

lemma mem_clOf {β : Type} {X : α → Set β} {T : Finset α} {i : α} :
    i ∈ clOf X T ↔ X i ⊆ ⋃ j ∈ T, X j := by
  classical
  simp only [clOf, Finset.mem_filter, Finset.mem_univ, true_and]

lemma subset_clOf {β : Type} (X : α → Set β) (T : Finset α) : T ⊆ clOf X T :=
  fun i hi => mem_clOf.2 (Set.subset_iUnion₂_of_subset i hi (le_refl _))

lemma union_clOf {β : Type} (X : α → Set β) (T : Finset α) :
    (⋃ j ∈ clOf X T, X j) = ⋃ j ∈ T, X j :=
  Set.Subset.antisymm (Set.iUnion₂_subset (fun _ hi => mem_clOf.1 hi)) (union_mono X (subset_clOf X T))

lemma clOf_mem_closedOf {β : Type} (X : α → Set β) (T : Finset α) : clOf X T ∈ closedOf X := by
  rw [mem_closedOf]; intro i hi; rw [union_clOf] at hi; exact mem_clOf.2 hi

lemma davisRel_iff {β : Type} (X : α → Set β) (S T : Finset α) :
    davisRel X S T ↔ S ⊆ clOf X T := by
  unfold davisRel
  constructor
  · intro h i hi; exact mem_clOf.2 ((Set.subset_iUnion₂_of_subset i hi (le_refl _)).trans h)
  · intro h; exact Set.iUnion₂_subset (fun i hi => mem_clOf.1 (h hi))

/-- The closure system of `X` induces Davis' relation of `X`. -/
lemma relOf_closedOf {β : Type} (X : α → Set β) : relOf (closedOf X) = davisRel X := by
  funext S T; apply propext
  rw [davisRel_iff]
  constructor
  · intro h; exact h _ (clOf_mem_closedOf X T) (subset_clOf X T)
  · intro h C hC hTC i hiS
    exact mem_closedOf.1 hC i ((mem_clOf.1 (h hiS)).trans (union_mono X hTC))

/-- For proper `X`, the closed sets form a T1 closure system. -/
lemma isT1_closedOf {β : Type} {X : α → Set β} (hX : DProper X) : IsT1 (closedOf X) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C hC D hD
    rw [mem_closedOf] at hC hD ⊢
    intro i hi
    exact Finset.mem_inter.2 ⟨hC i (hi.trans (union_mono X Finset.inter_subset_left)),
      hD i (hi.trans (union_mono X Finset.inter_subset_right))⟩
  · rw [mem_closedOf]; intro i _; exact Finset.mem_univ i
  · rw [mem_closedOf]; intro i hi
    exfalso
    obtain ⟨x, hx⟩ := hX.1 i
    obtain ⟨j, hj, -⟩ := Set.mem_iUnion₂.1 (hi hx)
    exact Finset.notMem_empty j hj
  · intro k; rw [mem_closedOf]; intro i hi
    rw [Finset.mem_singleton]
    by_contra hik
    apply hX.2 i k hik
    refine hi.trans (Set.iUnion₂_subset (fun j hj => ?_))
    obtain rfl := Finset.mem_singleton.1 hj
    exact le_refl _

/-- A T1 system is recovered from its relation: `C ∈ F` iff `cl_F C = C`. -/
lemma mem_iff_relOf {F : Finset (Finset α)} (hF : IsT1 F) (C : Finset α) :
    C ∈ F ↔ ∀ i, relOf F {i} C → i ∈ C := by
  constructor
  · intro hC i h; exact h C hC (le_refl _) (Finset.mem_singleton_self i)
  · intro h
    set D := (F.filter (fun E => C ⊆ E)).inf id with hD
    have hDF : D ∈ F := inf_mem_of_interClosed hF.1 hF.2.1 _ (Finset.filter_subset _ _)
    have hCD : C ⊆ D := Finset.le_inf (fun E hE => (Finset.mem_filter.1 hE).2)
    have hDC : D ⊆ C := by
      intro i hi
      apply h i
      intro E hE hCE
      rw [Finset.singleton_subset_iff]
      exact (Finset.inf_le (f := id) (Finset.mem_filter.2 ⟨hE, hCE⟩)) hi
    rw [Finset.Subset.antisymm hDC hCD] at hDF
    exact hDF

lemma relOf_injective {F G : Finset (Finset α)} (hF : IsT1 F) (hG : IsT1 G)
    (h : relOf F = relOf G) : F = G := by
  ext C; rw [mem_iff_relOf hF, mem_iff_relOf hG, h]

lemma relOf_smul (σ : Equiv.Perm α) (F : Finset (Finset α)) (S T : Finset α) :
    relOf (σ • F) (σ • S) (σ • T) ↔ relOf F S T := by
  constructor
  · intro h C hC hTC
    exact Finset.smul_finset_subset_smul_finset_iff.1
      (h (σ • C) (Finset.smul_mem_smul_finset hC) (Finset.smul_finset_subset_smul_finset_iff.2 hTC))
  · intro h C' hC' hTC'
    obtain ⟨C, hC, rfl⟩ := Finset.mem_smul_finset.1 hC'
    exact Finset.smul_finset_subset_smul_finset_iff.2
      (h C hC (Finset.smul_finset_subset_smul_finset_iff.1 hTC'))

/-- T1 closure systems → Davis lattices. -/
noncomputable def t1ToDavis : t1Sub α → DavisLat α := fun x => ⟨relOf x.1, relOf_mem_davisLat x.2⟩

lemma t1ToDavis_bijective : Function.Bijective (t1ToDavis (α := α)) := by
  constructor
  · intro x y h
    exact Subtype.ext (relOf_injective x.2 y.2 (congrArg Subtype.val h))
  · rintro ⟨R, β, X, hX, rfl⟩
    exact ⟨⟨closedOf X, isT1_closedOf hX⟩, Subtype.ext (relOf_closedOf X)⟩

lemma orbitRel_iff_davis (x y : t1Sub α) :
    MulAction.orbitRel (Equiv.Perm α) (t1Sub α) x y ↔ davisSetoid α (t1ToDavis x) (t1ToDavis y) := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨σ, rfl⟩
    refine ⟨σ⁻¹, fun S T => ?_⟩
    show relOf y.1 (σ⁻¹ • S) (σ⁻¹ • T) ↔ relOf (σ • y).1 S T
    rw [SubMulAction.val_smul, ← relOf_smul σ y.1 (σ⁻¹ • S) (σ⁻¹ • T), smul_inv_smul, smul_inv_smul]
  · rintro ⟨σ, h⟩
    refine ⟨σ⁻¹, Subtype.ext ?_⟩
    rw [SubMulAction.val_smul]
    apply relOf_injective (isT1_smul σ⁻¹ y.2) x.2
    funext S T; apply propext
    rw [← relOf_smul σ (σ⁻¹ • y.1) S T, smul_inv_smul]
    exact h S T

/-- **Davis' count equals the orbit count of T1 closure systems**: A235604(n) = `a n` for all `n`. -/
theorem davisCount_eq_a (n : ℕ) : davisCount n = a n := by
  unfold davisCount a MulAction.orbitRel.Quotient
  exact (Nat.card_congr (Quotient.congr (Equiv.ofBijective _ t1ToDavis_bijective)
    (fun x y => orbitRel_iff_davis x y))).symm

end davisEquiv


/-! ## Proposition I.11 (each ∅-slice: s(A) ≥ 2^{−e(A)})

Plain-language reading. Fix a ≠ b and any family A. `card_sl0_le_two_pow`: the number of G ∈ EFam a b whose ∅-slice
`sl0 a b G` equals A is at most 2^{|KK a b A ∖ A|} times the number of those G that in addition satisfy
S = "b-slice ⊆ ∅-slice". Here KK a b A = {T ⊆ α ∖ {a, b} : X ∩ T ∈ A for all X ∈ A} = K(A), so |KK a b A ∖ A| = e(A),
the number of upward-addable sets. (If A is not the ∅-slice of any G, the left side is 0.) Proof: delete from G the
b-slice members whose trace is not in the ∅-slice (`rmB`); the result is in EFam a b, has the same ∅-slice and
satisfies S; G is recovered from the result and the deleted set, which is a set of members insert b T with
T ∈ K(A) ∖ A. -/

section PropI11
variable {α : Type*} [DecidableEq α] [Fintype α]

/-- The b-slice members whose trace is not in the ∅-slice. -/
def rmB (a b : α) (G : Finset (Finset α)) : Finset (Finset α) :=
  G.filter (fun X => a ∉ X ∧ b ∈ X ∧ X \ {a, b} ∉ sl0 a b G)

lemma insert_sdiff_pair_eq {a b : α} {X : Finset α} (ha : a ∉ X) (hb : b ∈ X) : insert b (X \ {a, b}) = X := by
  ext z
  simp only [mem_insert, mem_sdiff, mem_singleton]
  constructor
  · rintro (rfl | ⟨hz, -⟩)
    · exact hb
    · exact hz
  · intro hz
    by_cases h : z = b
    · exact Or.inl h
    · exact Or.inr ⟨hz, fun h' => by rcases h' with rfl | rfl; exacts [ha hz, h rfl]⟩

/-- **Proposition I.11.** -/
theorem card_sl0_le_two_pow (a b : α) (A : Finset (Finset α)) :
    ((EFam a b).filter (fun G => sl0 a b G = A)).card ≤
      2 ^ (KK a b A \ A).card * ((EFam a b).filter (fun G => sl0 a b G = A ∧ slB' a b G ⊆ sl0 a b G)).card := by
  set SA := (EFam a b).filter (fun G => sl0 a b G = A ∧ slB' a b G ⊆ sl0 a b G)
  set P := ((KK a b A \ A).image (insert b)).powerset
  have hsl0 : ∀ G : Finset (Finset α), sl0 a b (G \ rmB a b G) = sl0 a b G := by
    intro G
    ext X
    simp only [sl0, rmB, mem_filter, mem_sdiff]
    constructor
    · rintro ⟨⟨hX, -⟩, h⟩; exact ⟨hX, h⟩
    · rintro ⟨hX, h⟩; exact ⟨⟨hX, fun h' => h.2 h'.2.2.1⟩, h⟩
  have key : ∀ G ∈ (EFam a b).filter (fun G => sl0 a b G = A), G \ rmB a b G ∈ SA ∧ rmB a b G ∈ P := by
    intro G hG
    rw [mem_filter] at hG
    obtain ⟨hE, hA⟩ := hG
    have hE' := hE
    rw [EFam, mem_filter] at hE'
    obtain ⟨-, hi, hu, he, hs, hna, hpair⟩ := hE'
    refine ⟨mem_filter.2 ⟨?_, by rw [hsl0, hA], ?_⟩, ?_⟩
    · rw [EFam, mem_filter]
      refine ⟨mem_univ _, ?_, ?_, ?_, ?_, fun h => hna (mem_sdiff.1 h).1, ?_⟩
      · intro X hX Y hY
        rw [mem_sdiff] at hX hY ⊢
        refine ⟨hi _ hX.1 _ hY.1, fun hm => ?_⟩
        obtain ⟨-, haXY, hbXY, hn⟩ := mem_filter.1 hm
        have hbX : b ∈ X := (mem_inter.1 hbXY).1
        have hbY : b ∈ Y := (mem_inter.1 hbXY).2
        by_cases haX : a ∈ X
        · have haY : a ∉ Y := fun h => haXY (mem_inter.2 ⟨haX, h⟩)
          have hY0 : Y \ {a, b} ∈ sl0 a b G := by
            by_contra h'
            exact hY.2 (mem_filter.2 ⟨hY.1, haY, hbY, h'⟩)
          have hYG := (mem_filter.1 hY0).1
          have e : (X ∩ Y) \ {a, b} = X ∩ (Y \ {a, b}) := by
            ext z; simp only [mem_sdiff, mem_inter]; tauto
          apply hn
          rw [e]
          refine mem_filter.2 ⟨hi _ hX.1 _ hYG, ?_, ?_⟩
          · intro h; have := (mem_inter.1 h).2; simp at this
          · intro h; have := (mem_inter.1 h).2; simp at this
        · have hX0 : X \ {a, b} ∈ sl0 a b G := by
            by_contra h'
            exact hX.2 (mem_filter.2 ⟨hX.1, haX, hbX, h'⟩)
          have hXG := (mem_filter.1 hX0).1
          have e : (X ∩ Y) \ {a, b} = (X \ {a, b}) ∩ Y := by
            ext z; simp only [mem_sdiff, mem_inter]; tauto
          apply hn
          rw [e]
          refine mem_filter.2 ⟨hi _ hXG _ hY.1, ?_, ?_⟩
          · intro h; have := (mem_inter.1 h).1; simp at this
          · intro h; have := (mem_inter.1 h).1; simp at this
      · exact mem_sdiff.2 ⟨hu, fun h => (mem_filter.1 h).2.1 (mem_univ a)⟩
      · exact mem_sdiff.2 ⟨he, fun h => by have := (mem_filter.1 h).2.2.1; simp at this⟩
      · intro z hz
        refine mem_sdiff.2 ⟨hs z hz, fun h => ?_⟩
        obtain ⟨-, haz, hbz, hn⟩ := mem_filter.1 h
        apply hn
        have e : ({z} : Finset α) \ {a, b} = ∅ := by
          rw [mem_singleton] at hbz
          subst hbz
          ext w; simp only [mem_sdiff, mem_singleton, mem_insert, notMem_empty, iff_false, not_and, not_or]
          intro hw; exact fun _ => not_not.2 hw
        rw [e]
        refine mem_filter.2 ⟨he, by simp, by simp⟩
      · exact mem_sdiff.2 ⟨hpair, fun h => (mem_filter.1 h).2.1 (mem_insert_self a _)⟩
    · intro Y hY
      obtain ⟨X, hX, rfl⟩ := mem_image.1 hY
      obtain ⟨hXG, haX, hbX⟩ := mem_filter.1 hX
      rw [mem_sdiff] at hXG
      rw [hsl0]
      by_contra h'
      exact hXG.2 (mem_filter.2 ⟨hXG.1, haX, hbX, h'⟩)
    · rw [mem_powerset]
      intro X hX
      obtain ⟨hXG, haX, hbX, hn⟩ := mem_filter.1 hX
      refine mem_image.2 ⟨X \ {a, b}, mem_sdiff.2 ⟨?_, by rw [← hA]; exact hn⟩, insert_sdiff_pair_eq haX hbX⟩
      rw [KK, mem_filter, mem_powerset]
      refine ⟨sub_O_iff.2 ⟨by simp, by simp⟩, fun Z hZ => ?_⟩
      rw [← hA] at hZ ⊢
      obtain ⟨hZG, haZ, hbZ⟩ := mem_filter.1 hZ
      have e : Z ∩ (X \ {a, b}) = Z ∩ X := by
        ext z; simp only [mem_inter, mem_sdiff, mem_insert, mem_singleton]
        constructor
        · rintro ⟨h1, h2, -⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩
          refine ⟨h1, h2, fun h => ?_⟩
          rcases h with rfl | rfl
          · exact haZ h1
          · exact hbZ h1
      rw [e]
      exact mem_filter.2 ⟨hi _ hZG _ hXG, fun h => haZ (mem_inter.1 h).1, fun h => hbZ (mem_inter.1 h).1⟩
  have h1 : ((EFam a b).filter (fun G => sl0 a b G = A)).card ≤ (SA ×ˢ P).card := by
    refine card_le_card_of_injOn (fun G => (G \ rmB a b G, rmB a b G)) ?_ ?_
    · intro G hG
      have := key G (mem_coe.1 hG)
      exact mem_coe.2 (mem_product.2 ⟨this.1, this.2⟩)
    · intro G _ G' _ h
      have h' : (G \ rmB a b G, rmB a b G) = (G' \ rmB a b G', rmB a b G') := h
      have e1 := (Prod.mk.inj h').1
      have e2 := (Prod.mk.inj h').2
      have hG1 : rmB a b G ⊆ G := filter_subset _ _
      have hG2 : rmB a b G' ⊆ G' := filter_subset _ _
      rw [← sdiff_union_of_subset hG1, ← sdiff_union_of_subset hG2, e1, e2]
  have h2 : (SA ×ˢ P).card ≤ 2 ^ (KK a b A \ A).card * SA.card := by
    rw [card_product, card_powerset, mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) card_image_le)
  exact h1.trans h2

end PropI11


/-! Corollary of Proposition I.11 (global form). Plain-language reading: for a, b and any t, the number of
G ∈ EFam a b whose ∅-slice A = sl0 a b G has at most t upward-addable sets (|KK a b A ∖ A| ≤ t) is at most 2^t times
the number of G ∈ EFam a b with S (b-slice ⊆ ∅-slice). Dividing by X_n = |EFam a b|: Pr[e ≤ t] ≤ 2^t·Pr[S], so
Pr[S] → 0 (Question I.2, via Prop I.7) forces Pr[e(∅-slice) ≤ t] → 0 for every fixed t. -/

section PropI11Cor
variable {α : Type*} [DecidableEq α] [Fintype α]

theorem card_small_e_le (a b : α) (t : ℕ) :
    ((EFam a b).filter (fun G => (KK a b (sl0 a b G) \ sl0 a b G).card ≤ t)).card ≤
      2 ^ t * ((EFam a b).filter (fun G => slB' a b G ⊆ sl0 a b G)).card := by
  set F := (EFam a b).filter (fun G => (KK a b (sl0 a b G) \ sl0 a b G).card ≤ t) with hF
  set S := (EFam a b).filter (fun G => slB' a b G ⊆ sl0 a b G) with hS
  set I := F.image (sl0 a b) with hI
  have h2 : ∀ A ∈ I, (F.filter (fun G => sl0 a b G = A)).card ≤ 2 ^ t * (S.filter (fun G => sl0 a b G = A)).card := by
    intro A hA
    obtain ⟨G0, hG0, rfl⟩ := mem_image.1 hA
    have he : (KK a b (sl0 a b G0) \ sl0 a b G0).card ≤ t := (mem_filter.1 hG0).2
    have e1 : (EFam a b).filter (fun G => sl0 a b G = sl0 a b G0 ∧ slB' a b G ⊆ sl0 a b G) =
        S.filter (fun G => sl0 a b G = sl0 a b G0) := by
      ext G; simp only [hS, mem_filter]; tauto
    calc (F.filter (fun G => sl0 a b G = sl0 a b G0)).card
        ≤ ((EFam a b).filter (fun G => sl0 a b G = sl0 a b G0)).card := by
          apply card_le_card
          intro G hG
          simp only [hF, mem_filter] at hG ⊢
          exact ⟨hG.1.1, hG.2⟩
      _ ≤ 2 ^ (KK a b (sl0 a b G0) \ sl0 a b G0).card *
            ((EFam a b).filter (fun G => sl0 a b G = sl0 a b G0 ∧ slB' a b G ⊆ sl0 a b G)).card :=
          card_sl0_le_two_pow a b _
      _ ≤ 2 ^ t * (S.filter (fun G => sl0 a b G = sl0 a b G0)).card := by
          rw [e1]
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) he)
  have h3 : ∑ A ∈ I, (S.filter (fun G => sl0 a b G = A)).card ≤ S.card := by
    rw [card_eq_sum_card_fiberwise (f := sl0 a b) (s := S) (t := I ∪ S.image (sl0 a b))
      (fun G hG => mem_union_right _ (mem_image_of_mem _ hG))]
    exact sum_le_sum_of_subset subset_union_left
  calc F.card = ∑ A ∈ I, (F.filter (fun G => sl0 a b G = A)).card := card_eq_sum_card_image _ _
    _ ≤ ∑ A ∈ I, 2 ^ t * (S.filter (fun G => sl0 a b G = A)).card := sum_le_sum h2
    _ = 2 ^ t * ∑ A ∈ I, (S.filter (fun G => sl0 a b G = A)).card := (mul_sum _ _ _).symm
    _ ≤ 2 ^ t * S.card := Nat.mul_le_mul_left _ h3

open Pointwise in
/-- **Corollary I.11 (in terms of Fix(τ)).** Plain-language reading: for a ≠ b and any t, the number of
G ∈ EFam a b whose ∅-slice has at most t upward-addable sets is at most 2^t · Fix(τ_ab), the number of T1 systems
fixed by the transposition (a b). Dividing by X_n: Pr[e ≤ t] ≤ 2^{t+1}·ρ_n, so ρ_n → 0 (Question I.2) forces
e(∅-slice) → ∞ in probability. -/
theorem card_small_e_le_fixed (a b : α) (hab : a ≠ b) (t : ℕ) :
    ((EFam a b).filter (fun G => (KK a b (sl0 a b G) \ sl0 a b G).card ≤ t)).card ≤
      2 ^ t * ((T1Fam α).filter (fun F => Equiv.swap a b • F = F)).card :=
  (card_small_e_le a b t).trans (Nat.mul_le_mul_left _ (card_fixed_swap_bracket a b hab).1)

/-- Plain-language reading: if T ⊆ α ∖ {a, b}, every proper subset of T is in A, and T lies below no member of A, then
T ∈ KK a b A (so T is upward-addable when T ∉ A). This is why e(A) is large for Alekseev-typical ∅-slices: every
missing set of the top partial layer qualifies. -/
lemma mem_KK_of_minimal (a b : α) {A : Finset (Finset α)} {T : Finset α} (hT : T ⊆ univ \ {a, b})
    (hsub : ∀ U, U ⊂ T → U ∈ A) (hbelow : ∀ X ∈ A, ¬ T ⊆ X) : T ∈ KK a b A := by
  rw [KK, mem_filter, mem_powerset]
  refine ⟨hT, fun X hX => hsub _ (Finset.ssubset_iff_subset_ne.2 ⟨inter_subset_right, fun h => hbelow X hX ?_⟩)⟩
  rw [← h]
  exact inter_subset_left

/-- Plain-language reading: e(sl0 G) = 0, i.e. KK a b (sl0 G) ∖ sl0 G = ∅, holds exactly when the co-pair
O = α ∖ {a, b} is a member of G. So the case t = 0 of `card_small_e_le` is Prop I.10's event O ∈ G. -/
lemma KK_sdiff_eq_empty_iff (a b : α) (G : Finset (Finset α)) :
    KK a b (sl0 a b G) \ sl0 a b G = ∅ ↔ univ \ {a, b} ∈ G := by
  constructor
  · intro h
    have hO : univ \ {a, b} ∈ KK a b (sl0 a b G) := by
      rw [KK, mem_filter, mem_powerset]
      refine ⟨subset_refl _, fun X hX => ?_⟩
      have hXO : X ⊆ univ \ {a, b} := sub_O_iff.2 (mem_filter.1 hX).2
      rw [inter_eq_left.2 hXO]
      exact hX
    by_contra hn
    have hm : univ \ {a, b} ∈ KK a b (sl0 a b G) \ sl0 a b G :=
      mem_sdiff.2 ⟨hO, fun h' => hn (mem_filter.1 h').1⟩
    rw [h] at hm
    exact notMem_empty _ hm
  · intro hO
    rw [eq_empty_iff_forall_notMem]
    intro T hT
    obtain ⟨hTK, hTn⟩ := mem_sdiff.1 hT
    rw [KK, mem_filter, mem_powerset] at hTK
    have hOs : univ \ {a, b} ∈ sl0 a b G := mem_filter.2 ⟨hO, by simp, by simp⟩
    have h1 := hTK.2 _ hOs
    rw [inter_eq_right.2 hTK.1] at h1
    exact hTn h1

/-- Plain-language reading (per-slice form of Prop I.10 (4), r(A) ≤ 1): for a ≠ b, |α| ≥ 4 and any family A not
containing O = α ∖ {a, b}, the members of EFam a b with ∅-slice A ∪ {O} are at most as many as those with ∅-slice A.
The map is G ↦ G ∖ {O}, as in `card_copair_le`. -/
theorem card_sl0_insert_copair_le (a b : α) (hab : a ≠ b) (hn : 4 ≤ Fintype.card α) (A : Finset (Finset α))
    (hA : univ \ {a, b} ∉ A) :
    ((EFam a b).filter (fun G => sl0 a b G = insert (univ \ {a, b}) A)).card ≤
      ((EFam a b).filter (fun G => sl0 a b G = A)).card := by
  have hOc : (univ \ {a, b} : Finset α).card = Fintype.card α - 2 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, card_pair hab]
  have hO2 : 2 ≤ (univ \ {a, b} : Finset α).card := by omega
  have haO : a ∉ (univ \ {a, b} : Finset α) := by simp
  have hbO : b ∉ (univ \ {a, b} : Finset α) := by simp
  have hOG : ∀ G, sl0 a b G = insert (univ \ {a, b}) A → univ \ {a, b} ∈ G := by
    intro G h
    have : univ \ {a, b} ∈ sl0 a b G := by rw [h]; exact mem_insert_self _ _
    exact (mem_filter.1 this).1
  refine card_le_card_of_injOn (fun G => G.erase (univ \ {a, b})) ?_ ?_
  · intro G hG
    have hG' := mem_coe.1 hG
    rw [mem_filter] at hG'
    have hOinG := hOG G hG'.2
    have himpE := imp_of_mem_EFam hG'.1
    have hE := hG'.1
    rw [EFam, mem_filter] at hE
    obtain ⟨-, hi, hu, he, hs, hna, hpair⟩ := hE
    rw [mem_coe, mem_filter, EFam, mem_filter]
    refine ⟨⟨mem_univ _, ?_, ?_, ?_, ?_, fun h => hna (mem_erase.1 h).2, ?_⟩, ?_⟩
    · intro X hX Y hY
      rw [mem_erase] at hX hY ⊢
      refine ⟨fun h => ?_, hi _ hX.2 _ hY.2⟩
      have hXO : univ \ {a, b} ⊆ X := h ▸ inter_subset_left
      have hYO : univ \ {a, b} ⊆ Y := h ▸ inter_subset_right
      have hb_of : ∀ W ∈ G, W ≠ univ \ {a, b} → univ \ {a, b} ⊆ W → b ∈ W := by
        intro W hW hne hsub
        by_contra hb
        have ha : a ∉ W := fun ha => hb (himpE W hW ha)
        apply hne
        refine le_antisymm (fun z hz => ?_) hsub
        rw [mem_sdiff, mem_insert, mem_singleton]
        refine ⟨mem_univ z, fun h' => ?_⟩
        rcases h' with e | e
        · exact ha (e ▸ hz)
        · exact hb (e ▸ hz)
      have hbXY : b ∈ X ∩ Y := mem_inter.2 ⟨hb_of X hX.2 hX.1 hXO, hb_of Y hY.2 hY.1 hYO⟩
      rw [h] at hbXY
      exact hbO hbXY
    · exact mem_erase.2 ⟨fun h => haO (h ▸ mem_univ a), hu⟩
    · refine mem_erase.2 ⟨fun h => ?_, he⟩
      rw [← h, card_empty] at hO2
      omega
    · intro z hz
      refine mem_erase.2 ⟨fun h => ?_, hs z hz⟩
      rw [← h, card_singleton] at hO2
      omega
    · exact mem_erase.2 ⟨fun h => haO (h ▸ mem_insert_self a {b}), hpair⟩
    · have e : sl0 a b (G.erase (univ \ {a, b})) = (sl0 a b G).erase (univ \ {a, b}) := by
        ext X; simp only [sl0, mem_filter, mem_erase]; tauto
      rw [e, hG'.2, erase_insert hA]
  · intro G hG G' hG' h
    have h1 := hOG G (mem_filter.1 (mem_coe.1 hG)).2
    have h2 := hOG G' (mem_filter.1 (mem_coe.1 hG')).2
    have h' : G.erase (univ \ {a, b}) = G'.erase (univ \ {a, b}) := h
    rw [← insert_erase h1, ← insert_erase h2, h']

end PropI11Cor


end Davis
