import ClosureSystems.T1Closure.TheoremB

/-! # T1 closure systems, part: TheoremD

Lemmas D1–D5, Theorem D (exact formula for the non-T1 count), the exact formula for Fix(τ).

Split from the single file Research/T1Closure.lean on 2026-11-14 (scripts/split_t1closure.py); the parts form a linear import chain, and Research/T1Closure.lean keeps the theorem index. -/

open Finset

namespace Davis

/-! ## Lemma D1 (weighted symmetrization), the first step of the exact formula for D(n) behind a(7)

Plain-language reading. `Imp F x y` : every member of `F` containing `x` contains `y` (x → y). `Aset F` = points `x`
with `{x} ∉ F`; `Bset F x` = points `y ≠ x` with `x → y` (= cl{x} \ {x}). `Wsum x y` = Σ 1/(|Aset F|·|Bset F x|) over the
Moore families `F` containing `∅` in which `x → y` (a rational number). `NonT1E α` = Moore families containing `∅` that
are not T1, so `(NonT1E (Fin n)).card = D(n) = A102894(n) − L(n)`.
Main theorem `card_NonT1E_eq_D1 : a ≠ b → |NonT1E α| = n(n−1)·Wsum a b` (n = |α|), as rationals. -/

section D1
open Pointwise
variable {α : Type*} [DecidableEq α] [Fintype α]

/-- `x → y` in `F`. -/
def Imp (F : Finset (Finset α)) (x y : α) : Prop := ∀ X ∈ F, x ∈ X → y ∈ X

instance (F : Finset (Finset α)) (x y : α) : Decidable (Imp F x y) := by
  unfold Imp; infer_instance

/-- The non-closed points. -/
def Aset (F : Finset (Finset α)) : Finset α := univ.filter (fun x => ({x} : Finset α) ∉ F)

/-- The points implied by `x`, other than `x`. -/
def Bset (F : Finset (Finset α)) (x : α) : Finset α := univ.filter (fun y => y ≠ x ∧ Imp F x y)

/-- The weighted sum `W(x, y)`. -/
def Wsum (x y : α) : ℚ :=
  ∑ F ∈ univ.filter (fun F : Finset (Finset α) =>
      InterClosed F ∧ (univ : Finset α) ∈ F ∧ (∅ : Finset α) ∈ F ∧ Imp F x y),
    1 / (((Aset F).card : ℚ) * (Bset F x).card)

omit [Fintype α] in
lemma mem_Aset {F : Finset (Finset α)} {x : α} [Fintype α] : x ∈ Aset F ↔ ({x} : Finset α) ∉ F := by
  simp [Aset]

lemma mem_Bset {F : Finset (Finset α)} {x y : α} : y ∈ Bset F x ↔ y ≠ x ∧ Imp F x y := by
  simp [Bset]

lemma mem_Aset_of_imp {F : Finset (Finset α)} {x y : α} (hxy : x ≠ y) (h : Imp F x y) : x ∈ Aset F := by
  rw [mem_Aset]; intro hx
  have := h {x} hx (mem_singleton_self x)
  exact hxy (mem_singleton.1 this).symm

lemma Bset_nonempty {F : Finset (Finset α)} (hF : InterClosed F) (hu : (univ : Finset α) ∈ F) {x : α}
    (hx : x ∈ Aset F) : (Bset F x).Nonempty := by
  rw [mem_Aset] at hx
  set C := (F.filter (fun X => x ∈ X)).inf id with hC
  have hCF : C ∈ F := inf_mem_of_interClosed hF hu _ (filter_subset _ _)
  have hxC : ({x} : Finset α) ⊆ C := Finset.le_inf (fun X hX => by
    rw [id, singleton_subset_iff]; exact (mem_filter.1 hX).2)
  have hne : C ≠ {x} := fun h => hx (by rw [← h]; exact hCF)
  obtain ⟨y, hyC, hyx⟩ : ∃ y ∈ C, y ≠ x := by
    by_contra hcon
    simp only [not_exists, not_and, ne_eq, not_not] at hcon
    exact hne (Subset.antisymm (fun z hz => mem_singleton.2 (hcon z hz)) hxC)
  refine ⟨y, mem_Bset.2 ⟨hyx, fun X hX hxX => ?_⟩⟩
  have : C ≤ id X := Finset.inf_le (f := id) (mem_filter.2 ⟨hX, hxX⟩)
  exact this hyC

lemma Aset_nonempty {F : Finset (Finset α)} (hF : InterClosed F) (hu : (univ : Finset α) ∈ F)
    (he : (∅ : Finset α) ∈ F) (hn : ¬ IsT1 F) : (Aset F).Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  apply hn
  refine ⟨hF, hu, he, fun i => ?_⟩
  by_contra hi
  have : i ∈ Aset F := mem_Aset.2 hi
  rw [h] at this; exact notMem_empty i this

lemma weight_sum_one {F : Finset (Finset α)} (hF : InterClosed F) (hu : (univ : Finset α) ∈ F)
    (he : (∅ : Finset α) ∈ F) (hn : ¬ IsT1 F) :
    ∑ x ∈ Aset F, ∑ y ∈ Bset F x, (1 : ℚ) / (((Aset F).card : ℚ) * (Bset F x).card) = 1 := by
  have hA : ((Aset F).card : ℚ) ≠ 0 := by
    have := (Aset_nonempty hF hu he hn).card_pos; positivity
  have inner : ∀ x ∈ Aset F, ∑ y ∈ Bset F x, (1 : ℚ) / (((Aset F).card : ℚ) * (Bset F x).card)
      = 1 / (Aset F).card := by
    intro x hx
    have hB : ((Bset F x).card : ℚ) ≠ 0 := by
      have := (Bset_nonempty hF hu hx).card_pos; positivity
    rw [sum_const, nsmul_eq_mul]
    field_simp
  rw [sum_congr rfl inner, sum_const, nsmul_eq_mul]
  field_simp

/-- Double counting: `D = Σ_{x ≠ y} W(x, y)`. -/
theorem card_NonT1E_eq_sum :
    ((NonT1E α).card : ℚ) = ∑ x : α, ∑ y ∈ univ.filter (fun y => y ≠ x), Wsum x y := by
  set P : Finset (Finset α) → Finset (α × α) := fun F => (Aset F ×ˢ univ).filter (fun p => p.2 ∈ Bset F p.1)
    with hP
  set S : α × α → Finset (Finset (Finset α)) := fun p => univ.filter (fun F : Finset (Finset α) =>
      InterClosed F ∧ (univ : Finset α) ∈ F ∧ (∅ : Finset α) ∈ F ∧ Imp F p.1 p.2) with hS
  set T : Finset (α × α) := univ.filter (fun p : α × α => p.1 ≠ p.2) with hT
  set g : Finset (Finset α) → α × α → ℚ := fun F p => 1 / (((Aset F).card : ℚ) * (Bset F p.1).card) with hg
  calc ((NonT1E α).card : ℚ) = ∑ F ∈ NonT1E α, (1 : ℚ) := by simp
    _ = ∑ F ∈ NonT1E α, ∑ x ∈ Aset F, ∑ y ∈ Bset F x,
          (1 : ℚ) / (((Aset F).card : ℚ) * (Bset F x).card) := by
        refine sum_congr rfl (fun F hF => ?_)
        simp only [NonT1E, mem_filter, mem_univ, true_and] at hF
        exact (weight_sum_one hF.1 hF.2.1 hF.2.2.1 hF.2.2.2).symm
    _ = ∑ F ∈ NonT1E α, ∑ p ∈ P F, g F p := by
        refine sum_congr rfl (fun F _ => ?_)
        exact (sum_finset_product' (P F) (Aset F) (Bset F) (fun p => by simp [hP])
          (f := fun x _ => (1 : ℚ) / (((Aset F).card : ℚ) * (Bset F x).card))).symm
    _ = ∑ p ∈ T, ∑ F ∈ S p, g F p := by
        refine sum_comm' (fun F p => ?_)
        simp only [hP, hS, hT, NonT1E, mem_filter, mem_univ, true_and, and_true, mem_product, mem_Bset]
        constructor
        · rintro ⟨⟨hi, hu, he, -⟩, -, hne, himp⟩
          exact ⟨⟨hi, hu, he, himp⟩, Ne.symm hne⟩
        · rintro ⟨⟨hi, hu, he, himp⟩, hne⟩
          have hA := mem_Aset_of_imp hne himp
          refine ⟨⟨hi, hu, he, fun hT1 => (mem_Aset.1 hA) (hT1.2.2.2 p.1)⟩, hA, Ne.symm hne, himp⟩
    _ = ∑ p ∈ T, Wsum p.1 p.2 := by
        refine sum_congr rfl (fun p _ => ?_)
        simp only [Wsum, hS, hg]
    _ = ∑ x : α, ∑ y ∈ univ.filter (fun y => y ≠ x), Wsum x y := by
        rw [sum_finset_product' T univ (fun x => univ.filter (fun y => y ≠ x))
          (fun p => by simp [hT, ne_comm])]

lemma interClosed_smul (σ : Equiv.Perm α) {F : Finset (Finset α)} (hF : InterClosed F) :
    InterClosed (σ • F) := by
  intro U hU V hV
  rw [← inv_smul_mem_iff] at hU hV ⊢
  rw [smul_finset_inter]
  exact hF _ hU _ hV

lemma imp_smul (σ : Equiv.Perm α) (F : Finset (Finset α)) (x y : α) :
    Imp (σ • F) (σ • x) (σ • y) ↔ Imp F x y := by
  constructor
  · intro h X hX hxX
    exact (smul_mem_smul_finset_iff σ).1 (h (σ • X) (smul_mem_smul_finset hX) (smul_mem_smul_finset hxX))
  · intro h X' hX' hx'
    obtain ⟨X, hX, rfl⟩ := mem_smul_finset.1 hX'
    exact smul_mem_smul_finset (h X hX ((smul_mem_smul_finset_iff σ).1 hx'))

lemma Aset_smul (σ : Equiv.Perm α) (F : Finset (Finset α)) : Aset (σ • F) = σ • Aset F := by
  ext z
  rw [mem_Aset, ← inv_smul_mem_iff (a := σ) (b := z) (s := Aset F), mem_Aset, ← inv_smul_mem_iff,
    smul_finset_singleton]

lemma Bset_smul (σ : Equiv.Perm α) (F : Finset (Finset α)) (x : α) :
    Bset (σ • F) (σ • x) = σ • Bset F x := by
  ext z
  rw [mem_Bset, ← inv_smul_mem_iff, mem_Bset]
  have h1 : z = σ • (σ⁻¹ • z) := (smul_inv_smul σ z).symm
  constructor
  · rintro ⟨hne, himp⟩
    rw [h1, imp_smul] at himp
    exact ⟨fun h => hne (by rw [h1, h]), himp⟩
  · rintro ⟨hne, himp⟩
    refine ⟨fun h => hne (by rw [h, inv_smul_smul]), ?_⟩
    rw [h1, imp_smul]; exact himp

lemma Wsum_smul (σ : Equiv.Perm α) (x y : α) : Wsum (σ • x) (σ • y) = Wsum x y := by
  unfold Wsum
  symm
  refine sum_nbij' (fun F => σ • F) (fun F => σ⁻¹ • F) ?_ ?_ ?_ ?_ ?_
  · intro F hF
    simp only [mem_filter, mem_univ, true_and] at hF ⊢
    obtain ⟨hi, hu, he, himp⟩ := hF
    refine ⟨interClosed_smul σ hi, ?_, ?_, (imp_smul σ F x y).2 himp⟩
    · rw [← inv_smul_mem_iff, smul_finset_univ]; exact hu
    · rw [← inv_smul_mem_iff, smul_finset_empty]; exact he
  · intro F hF
    simp only [mem_filter, mem_univ, true_and] at hF ⊢
    obtain ⟨hi, hu, he, himp⟩ := hF
    refine ⟨interClosed_smul σ⁻¹ hi, ?_, ?_, ?_⟩
    · rw [← inv_smul_mem_iff, inv_inv, smul_finset_univ]; exact hu
    · rw [← inv_smul_mem_iff, inv_inv, smul_finset_empty]; exact he
    · have := (imp_smul σ⁻¹ F (σ • x) (σ • y)).2 himp
      rwa [inv_smul_smul, inv_smul_smul] at this
  · intro F _; exact inv_smul_smul σ F
  · intro F _; exact smul_inv_smul σ F
  · intro F _
    rw [Aset_smul, Bset_smul, card_smul_finset, card_smul_finset]

lemma exists_perm_pair {x y a b : α} (hxy : x ≠ y) (hab : a ≠ b) :
    ∃ σ : Equiv.Perm α, σ • x = a ∧ σ • y = b := by
  set y' := Equiv.swap x a y with hy'
  have hy'a : y' ≠ a := by
    intro h
    rw [hy', Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at h
    exact hxy h.symm
  refine ⟨Equiv.swap y' b * Equiv.swap x a, ?_, ?_⟩
  · rw [mul_smul, Equiv.Perm.smul_def, Equiv.Perm.smul_def, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne (Ne.symm hy'a) hab]
  · rw [mul_smul, Equiv.Perm.smul_def, Equiv.Perm.smul_def, ← hy', Equiv.swap_apply_left]

/-- **Lemma D1.** `D = n(n−1)·W(a, b)` for any two distinct points `a, b`. -/
theorem card_NonT1E_eq_D1 (a b : α) (hab : a ≠ b) :
    ((NonT1E α).card : ℚ) = ((Fintype.card α * (Fintype.card α - 1) : ℕ) : ℚ) * Wsum a b := by
  rw [card_NonT1E_eq_sum]
  have hW : ∀ x : α, ∀ y ∈ univ.filter (fun y => y ≠ x), Wsum x y = Wsum a b := by
    intro x y hy
    rw [mem_filter] at hy
    obtain ⟨σ, hσx, hσy⟩ := exists_perm_pair (Ne.symm hy.2) hab
    rw [← hσx, ← hσy, Wsum_smul]
  rw [sum_congr rfl (fun x _ => sum_congr rfl (hW x))]
  simp only [sum_const, nsmul_eq_mul]
  have hc : ∀ x : α, (univ.filter (fun y => y ≠ x)).card = Fintype.card α - 1 := by
    intro x
    rw [filter_ne' univ x, card_erase_of_mem (mem_univ x), card_univ]
  simp only [hc, sum_const, card_univ, nsmul_eq_mul]
  push_cast
  ring

end D1


/-! ## Lemmas D2 and D4 (slices and weights): Theorem D in slice form

Plain-language reading. Fix points a ≠ b and O = univ \ {a, b}. A family F with a → b is cut into its slices
`sl0` = members avoiding a and b, `slB` = members containing b but not a, with b removed, and `slAB` = members
containing both, with a and b removed. `glue P H G` = P ∪ {Y ∪ {b}} ∪ {T ∪ {a, b}} is the inverse.
`TripleOK a b P H G`: all members inside O; P ∩-closed with ∅ ∈ P; H ∩-closed; G ∩-closed with O ∈ G; and
X ∩ Y ∈ P, X ∩ T ∈ P, Y ∩ T ∈ H for X ∈ P, Y ∈ H, T ∈ G (this is H ⊆ K(P), G ⊆ K(P) ∩ K(H)).
`wSlice P H G` = 1/((1 + #{z ∈ O : {z} ∉ P} + [∅ ∉ H]) · (1 + |∩G|)).
Main theorem `Wsum_eq_slices`: W(a, b) = Σ over triples (P, H, G) with `TripleOK` of `wSlice P H G`.
With Lemma D1 (`card_NonT1E_eq_D1`) this gives D(n) = n(n−1)·Σ_{(P,H,G)} wSlice — the formula evaluated in
scripts/nonT1_count*.py — and Lemma D5 (`nuK_eq`) is the Möbius step used there for the sum over G. -/

section D24
open Pointwise
variable {α : Type*} [DecidableEq α] [Fintype α]

lemma mem_inf_id {s : Finset (Finset α)} {y : α} : y ∈ s.inf id ↔ ∀ X ∈ s, y ∈ X := by
  constructor
  · intro h X hX; exact (Finset.inf_le (f := id) hX) h
  · intro h
    have : ({y} : Finset α) ≤ s.inf id := Finset.le_inf (fun X hX => singleton_subset_iff.2 (h X hX))
    exact this (mem_singleton_self y)

/-- Slice with trace ∅. -/
def sl0 (a b : α) (F : Finset (Finset α)) : Finset (Finset α) := F.filter (fun X => a ∉ X ∧ b ∉ X)
/-- Slice with trace {b}, with b removed. -/
def slB (a b : α) (F : Finset (Finset α)) : Finset (Finset α) :=
  (F.filter (fun X => a ∉ X ∧ b ∈ X)).image (fun X => X.erase b)
/-- Slice with trace {a, b}, with a and b removed. -/
def slAB (a b : α) (F : Finset (Finset α)) : Finset (Finset α) :=
  (F.filter (fun X => a ∈ X ∧ b ∈ X)).image (fun X => X \ {a, b})
/-- Reassembling a family from its three slices. -/
def glue (a b : α) (P H G : Finset (Finset α)) : Finset (Finset α) :=
  P ∪ H.image (insert b) ∪ G.image (fun T => insert a (insert b T))

/-- The conditions of Lemma D2 on a triple of slices. -/
def TripleOK (a b : α) (P H G : Finset (Finset α)) : Prop :=
  (∀ X ∈ P, a ∉ X ∧ b ∉ X) ∧ (∀ X ∈ H, a ∉ X ∧ b ∉ X) ∧ (∀ X ∈ G, a ∉ X ∧ b ∉ X) ∧
  InterClosed P ∧ (∅ : Finset α) ∈ P ∧ InterClosed H ∧ InterClosed G ∧ (univ \ {a, b}) ∈ G ∧
  (∀ X ∈ P, ∀ Y ∈ H, X ∩ Y ∈ P) ∧ (∀ X ∈ P, ∀ T ∈ G, X ∩ T ∈ P) ∧ (∀ Y ∈ H, ∀ T ∈ G, Y ∩ T ∈ H)

noncomputable instance (a b : α) (P H G : Finset (Finset α)) : Decidable (TripleOK a b P H G) :=
  Classical.dec _

/-- The weight of a triple (Lemma D4). -/
def wSlice (a b : α) (P H G : Finset (Finset α)) : ℚ :=
  1 / ((1 + (((univ \ {a, b}).filter (fun z => ({z} : Finset α) ∉ P)).card : ℚ) +
      (if (∅ : Finset α) ∈ H then 0 else 1)) * (1 + ((G.inf id).card : ℚ)))

lemma glue_mem {a b : α} {P H G : Finset (Finset α)} {X : Finset α} :
    X ∈ glue a b P H G ↔ X ∈ P ∨ (∃ Y ∈ H, insert b Y = X) ∨ (∃ T ∈ G, insert a (insert b T) = X) := by
  simp [glue]

omit [Fintype α] in
lemma insert_insert_sdiff {a b : α} {X : Finset α} (ha : a ∈ X) (hb : b ∈ X) :
    insert a (insert b (X \ {a, b})) = X := by
  ext z; simp only [mem_insert, mem_sdiff, mem_singleton]
  constructor
  · rintro (rfl | rfl | ⟨h, -⟩)
    · exact ha
    · exact hb
    · exact h
  · intro h
    by_cases hza : z = a
    · exact Or.inl hza
    by_cases hzb : z = b
    · exact Or.inr (Or.inl hzb)
    exact Or.inr (Or.inr ⟨h, by rintro (h' | h') <;> contradiction⟩)

omit [Fintype α] in
lemma insert_insert_sdiff' {a b : α} {T : Finset α} (ha : a ∉ T) (hb : b ∉ T) :
    insert a (insert b T) \ {a, b} = T := by
  ext z; simp only [mem_sdiff, mem_insert, mem_singleton]
  constructor
  · rintro ⟨rfl | rfl | h, h'⟩
    · exact absurd (Or.inl rfl) h'
    · exact absurd (Or.inr rfl) h'
    · exact h
  · intro h
    refine ⟨Or.inr (Or.inr h), ?_⟩
    rintro (rfl | rfl)
    · exact ha h
    · exact hb h

theorem Wsum_eq_slices (a b : α) (hab : a ≠ b) :
    Wsum a b = ∑ t ∈ univ.filter (fun t : Finset (Finset α) × Finset (Finset α) × Finset (Finset α) =>
        TripleOK a b t.1 t.2.1 t.2.2), wSlice a b t.1 t.2.1 t.2.2 := by
  have e1 : ∀ X Y : Finset α, b ∉ X → X ∩ Y.erase b = X ∩ Y := by
    intro X Y hb; ext z; simp only [mem_inter, mem_erase]
    constructor
    · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => hb (h ▸ h1), h2⟩
  have e2 : ∀ X Y : Finset α, a ∉ X → b ∉ X → X ∩ (Y \ {a, b}) = X ∩ Y := by
    intro X Y ha hb; ext z; simp only [mem_inter, mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h1, h2, -⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, h2, by rintro (rfl | rfl) <;> contradiction⟩
  have e3 : ∀ X Y : Finset α, a ∉ X → X.erase b ∩ (Y \ {a, b}) = (X ∩ Y).erase b := by
    intro X Y ha; ext z; simp only [mem_inter, mem_erase, mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, -⟩; exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h2⟩, h3, by rintro (rfl | rfl) <;> contradiction⟩
  have e4 : ∀ X Y : Finset α, (X ∩ Y).erase b = X.erase b ∩ Y.erase b := by
    intro X Y; ext z; simp only [mem_inter, mem_erase]; tauto
  unfold Wsum
  refine sum_nbij' (fun F => (sl0 a b F, slB a b F, slAB a b F)) (fun t => glue a b t.1 t.2.1 t.2.2)
    ?_ ?_ ?_ ?_ ?_
  · -- slices of an admissible family satisfy the conditions
    intro F hF
    simp only [mem_filter, mem_univ, true_and] at hF ⊢
    obtain ⟨hi, hu, he, himp⟩ := hF
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro X hX; exact (mem_filter.1 hX).2
    · intro X hX
      obtain ⟨X', hX', rfl⟩ := mem_image.1 hX
      have h := (mem_filter.1 hX').2
      exact ⟨fun h' => h.1 (mem_of_mem_erase h'), notMem_erase b X'⟩
    · intro X hX
      obtain ⟨X', -, rfl⟩ := mem_image.1 hX
      simp
    · intro X hX Y hY
      have h1 := mem_filter.1 hX; have h2 := mem_filter.1 hY
      exact mem_filter.2 ⟨hi _ h1.1 _ h2.1, fun h => h1.2.1 (mem_inter.1 h).1, fun h => h1.2.2 (mem_inter.1 h).1⟩
    · exact mem_filter.2 ⟨he, notMem_empty a, notMem_empty b⟩
    · intro Y hY Y' hY'
      obtain ⟨X, hX, rfl⟩ := mem_image.1 hY
      obtain ⟨X', hX', rfl⟩ := mem_image.1 hY'
      have h1 := mem_filter.1 hX; have h2 := mem_filter.1 hX'
      exact mem_image.2 ⟨X ∩ X', mem_filter.2 ⟨hi _ h1.1 _ h2.1, fun h => h1.2.1 (mem_inter.1 h).1,
        mem_inter.2 ⟨h1.2.2, h2.2.2⟩⟩, e4 X X'⟩
    · intro T hT T' hT'
      obtain ⟨X, hX, rfl⟩ := mem_image.1 hT
      obtain ⟨X', hX', rfl⟩ := mem_image.1 hT'
      have h1 := mem_filter.1 hX; have h2 := mem_filter.1 hX'
      exact mem_image.2 ⟨X ∩ X', mem_filter.2 ⟨hi _ h1.1 _ h2.1, mem_inter.2 ⟨h1.2.1, h2.2.1⟩,
        mem_inter.2 ⟨h1.2.2, h2.2.2⟩⟩, inter_sdiff_pair X X' a b⟩
    · exact mem_image.2 ⟨univ, mem_filter.2 ⟨hu, mem_univ a, mem_univ b⟩, rfl⟩
    · intro X hX Y hY
      obtain ⟨X', hX', rfl⟩ := mem_image.1 hY
      have h1 := mem_filter.1 hX; have h2 := mem_filter.1 hX'
      rw [e1 X X' h1.2.2]
      exact mem_filter.2 ⟨hi _ h1.1 _ h2.1, fun h => h1.2.1 (mem_inter.1 h).1, fun h => h1.2.2 (mem_inter.1 h).1⟩
    · intro X hX T hT
      obtain ⟨X', hX', rfl⟩ := mem_image.1 hT
      have h1 := mem_filter.1 hX; have h2 := mem_filter.1 hX'
      rw [e2 X X' h1.2.1 h1.2.2]
      exact mem_filter.2 ⟨hi _ h1.1 _ h2.1, fun h => h1.2.1 (mem_inter.1 h).1, fun h => h1.2.2 (mem_inter.1 h).1⟩
    · intro Y hY T hT
      obtain ⟨X, hX, rfl⟩ := mem_image.1 hY
      obtain ⟨X', hX', rfl⟩ := mem_image.1 hT
      have h1 := mem_filter.1 hX; have h2 := mem_filter.1 hX'
      rw [e3 X X' h1.2.1]
      exact mem_image.2 ⟨X ∩ X', mem_filter.2 ⟨hi _ h1.1 _ h2.1, fun h => h1.2.1 (mem_inter.1 h).1,
        mem_inter.2 ⟨h1.2.2, h2.2.2⟩⟩, rfl⟩
  · -- a glued triple is an admissible family
    intro t ht
    obtain ⟨P, H, G⟩ := t
    simp only [mem_filter, mem_univ, true_and] at ht ⊢
    obtain ⟨hP, hH, hG, hiP, heP, hiH, hiG, hOG, hPH, hPG, hHG⟩ := ht
    refine ⟨?_, ?_, glue_mem.2 (Or.inl heP), ?_⟩
    · intro X hX Y hY
      rw [glue_mem] at hX hY ⊢
      rcases hX with hX | ⟨Y1, hY1, rfl⟩ | ⟨T1, hT1, rfl⟩ <;>
        rcases hY with hY | ⟨Y2, hY2, rfl⟩ | ⟨T2, hT2, rfl⟩
      · exact Or.inl (hiP _ hX _ hY)
      · left
        have : X ∩ insert b Y2 = X ∩ Y2 := by
          ext z; simp only [mem_inter, mem_insert]
          constructor
          · rintro ⟨h1, rfl | h2⟩
            · exact absurd h1 (hP X hX).2
            · exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩; exact ⟨h1, Or.inr h2⟩
        rw [this]; exact hPH _ hX _ hY2
      · left
        have : X ∩ insert a (insert b T2) = X ∩ T2 := by
          ext z; simp only [mem_inter, mem_insert]
          constructor
          · rintro ⟨h1, rfl | rfl | h2⟩
            · exact absurd h1 (hP X hX).1
            · exact absurd h1 (hP X hX).2
            · exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩; exact ⟨h1, Or.inr (Or.inr h2)⟩
        rw [this]; exact hPG _ hX _ hT2
      · left
        have : insert b Y1 ∩ Y = Y ∩ Y1 := by
          ext z; simp only [mem_inter, mem_insert]
          constructor
          · rintro ⟨rfl | h1, h2⟩
            · exact absurd h2 (hP Y hY).2
            · exact ⟨h2, h1⟩
          · rintro ⟨h1, h2⟩; exact ⟨Or.inr h2, h1⟩
        rw [this]; exact hPH _ hY _ hY1
      · right; left
        refine ⟨Y1 ∩ Y2, hiH _ hY1 _ hY2, ?_⟩
        ext z; simp only [mem_inter, mem_insert]; tauto
      · right; left
        refine ⟨Y1 ∩ T2, hHG _ hY1 _ hT2, ?_⟩
        ext z; simp only [mem_inter, mem_insert]
        constructor
        · rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩
          · exact ⟨Or.inr h1, Or.inr (Or.inr h2)⟩
        · rintro ⟨h1 | h1, h2 | h2 | h2⟩
          · exact Or.inl h1
          · exact Or.inl h1
          · exact Or.inl h1
          · exact absurd (h2 ▸ h1) (hH Y1 hY1).1
          · exact Or.inl h2
          · exact Or.inr ⟨h1, h2⟩
      · left
        have : insert a (insert b T1) ∩ Y = Y ∩ T1 := by
          ext z; simp only [mem_inter, mem_insert]
          constructor
          · rintro ⟨rfl | rfl | h1, h2⟩
            · exact absurd h2 (hP Y hY).1
            · exact absurd h2 (hP Y hY).2
            · exact ⟨h2, h1⟩
          · rintro ⟨h1, h2⟩; exact ⟨Or.inr (Or.inr h2), h1⟩
        rw [this]; exact hPG _ hY _ hT1
      · right; left
        refine ⟨Y2 ∩ T1, hHG _ hY2 _ hT1, ?_⟩
        ext z; simp only [mem_inter, mem_insert]
        constructor
        · rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩
          · exact ⟨Or.inr (Or.inr h2), Or.inr h1⟩
        · rintro ⟨h1 | h1 | h1, h2 | h2⟩
          · exact Or.inl h2
          · exact absurd (h1 ▸ h2) (hH Y2 hY2).1
          · exact Or.inl h1
          · exact Or.inl h1
          · exact Or.inl h2
          · exact Or.inr ⟨h2, h1⟩
      · right; right
        refine ⟨T1 ∩ T2, hiG _ hT1 _ hT2, ?_⟩
        ext z; simp only [mem_inter, mem_insert]; tauto
    · rw [glue_mem]; right; right
      refine ⟨univ \ {a, b}, hOG, ?_⟩
      ext z; simp only [mem_insert, mem_sdiff, mem_univ, true_and, mem_singleton, true_iff]; tauto
    · intro X hX haX
      rw [glue_mem] at hX
      rcases hX with hX | ⟨Y, hY, rfl⟩ | ⟨T, -, rfl⟩
      · exact absurd haX (hP X hX).1
      · rcases mem_insert.1 haX with h | h
        · exact absurd h hab
        · exact absurd h (hH Y hY).1
      · exact mem_insert_of_mem (mem_insert_self b T)
  · -- glue ∘ slices = id
    intro F hF
    simp only [mem_filter, mem_univ, true_and] at hF
    obtain ⟨-, -, -, himp⟩ := hF
    ext X
    simp only [glue_mem, sl0, slB, slAB, mem_filter, mem_image]
    constructor
    · rintro (⟨hX, -⟩ | ⟨Y, ⟨X', ⟨hX', -, hb⟩, rfl⟩, rfl⟩ | ⟨T, ⟨X', ⟨hX', ha, hb⟩, rfl⟩, rfl⟩)
      · exact hX
      · rw [insert_erase hb]; exact hX'
      · rw [insert_insert_sdiff ha hb]; exact hX'
    · intro hX
      by_cases ha : a ∈ X
      · have hb := himp X hX ha
        right; right
        exact ⟨X \ {a, b}, ⟨X, ⟨hX, ha, hb⟩, rfl⟩, insert_insert_sdiff ha hb⟩
      · by_cases hb : b ∈ X
        · right; left
          exact ⟨X.erase b, ⟨X, ⟨hX, ha, hb⟩, rfl⟩, insert_erase hb⟩
        · left; exact ⟨hX, ha, hb⟩
  · -- slices ∘ glue = id
    intro t ht
    obtain ⟨P, H, G⟩ := t
    simp only [mem_filter, mem_univ, true_and] at ht
    obtain ⟨hP, hH, hG, -⟩ := ht
    simp only [Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · ext X
      simp only [sl0, mem_filter, glue_mem]
      constructor
      · rintro ⟨hX | ⟨Y, -, rfl⟩ | ⟨T, -, rfl⟩, ha, hb⟩
        · exact hX
        · exact absurd (mem_insert_self b Y) hb
        · exact absurd (mem_insert_self a _) ha
      · intro hX; exact ⟨Or.inl hX, hP X hX⟩
    · ext Y
      simp only [slB, mem_filter, mem_image, glue_mem]
      constructor
      · rintro ⟨X, ⟨hX | ⟨Y', hY', rfl⟩ | ⟨T, -, rfl⟩, ha, hb⟩, rfl⟩
        · exact absurd hb (hP X hX).2
        · rw [erase_insert (hH Y' hY').2]; exact hY'
        · exact absurd (mem_insert_self a _) ha
      · intro hY
        refine ⟨insert b Y, ⟨Or.inr (Or.inl ⟨Y, hY, rfl⟩), ?_, mem_insert_self b Y⟩, erase_insert (hH Y hY).2⟩
        rw [mem_insert, not_or]; exact ⟨hab, (hH Y hY).1⟩
    · ext T
      simp only [slAB, mem_filter, mem_image, glue_mem]
      constructor
      · rintro ⟨X, ⟨hX | ⟨Y, hY, rfl⟩ | ⟨T', hT', rfl⟩, ha, hb⟩, rfl⟩
        · exact absurd ha (hP X hX).1
        · rcases mem_insert.1 ha with h | h
          · exact absurd h hab
          · exact absurd h (hH Y hY).1
        · rw [insert_insert_sdiff' (hG T' hT').1 (hG T' hT').2]; exact hT'
      · intro hT
        exact ⟨insert a (insert b T), ⟨Or.inr (Or.inr ⟨T, hT, rfl⟩), mem_insert_self a _,
          mem_insert_of_mem (mem_insert_self b T)⟩, insert_insert_sdiff' (hG T hT).1 (hG T hT).2⟩
  · -- the weights agree (Lemma D4)
    intro F hF
    simp only [mem_filter, mem_univ, true_and] at hF
    obtain ⟨-, hu, -, himp⟩ := hF
    unfold wSlice
    set C := (F.filter (fun X => a ∈ X)).inf id with hC
    have hmemC : ∀ y, y ∈ C ↔ Imp F a y := by
      intro y; rw [hC, mem_inf_id]
      constructor
      · intro h X hX hax; exact h X (mem_filter.2 ⟨hX, hax⟩)
      · intro h X hX; exact h X (mem_filter.1 hX).1 (mem_filter.1 hX).2
    have haC : a ∈ C := (hmemC a).2 (fun X _ h => h)
    have hbC : b ∈ C := (hmemC b).2 himp
    -- |A(F)|
    have hA : ((Aset F).card : ℚ) = 1 + (((univ \ {a, b}).filter
        (fun z => ({z} : Finset α) ∉ sl0 a b F)).card : ℚ) +
        (if (∅ : Finset α) ∈ slB a b F then 0 else 1) := by
      have hsplit : (univ : Finset α) = insert a (insert b (univ \ {a, b})) := by
        ext z; simp only [mem_univ, mem_insert, mem_sdiff, mem_singleton, true_iff, true_and]; tauto
      have hna : a ∉ insert b (univ \ {a, b}) := by
        rw [mem_insert, not_or]; exact ⟨hab, by simp⟩
      have hnb : b ∉ (univ \ {a, b}) := by simp
      have haA : ({a} : Finset α) ∉ F := mem_Aset.1 (mem_Aset_of_imp hab himp)
      have hO : (univ \ {a, b}).filter (fun z => ({z} : Finset α) ∉ F) =
          (univ \ {a, b}).filter (fun z => ({z} : Finset α) ∉ sl0 a b F) := by
        refine filter_congr (fun z hz => ?_)
        have hz' : z ≠ a ∧ z ≠ b := by
          simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at hz; exact hz
        simp only [sl0, mem_filter, mem_singleton]
        constructor
        · intro h h'; exact h h'.1
        · intro h h'; exact h ⟨h', fun e => hz'.1 e.symm, fun e => hz'.2 e.symm⟩
      have hbH : ({b} : Finset α) ∈ F ↔ (∅ : Finset α) ∈ slB a b F := by
        simp only [slB, mem_image, mem_filter]
        constructor
        · intro h
          exact ⟨{b}, ⟨h, by rw [mem_singleton]; exact hab, mem_singleton_self b⟩, by simp⟩
        · rintro ⟨X, ⟨hX, -, hbX⟩, hXe⟩
          have : X = {b} := by
            ext z; simp only [mem_singleton]
            constructor
            · intro hz
              by_contra hzb
              have : z ∈ X.erase b := mem_erase.2 ⟨hzb, hz⟩
              rw [hXe] at this; exact notMem_empty z this
            · rintro rfl; exact hbX
          rw [← this]; exact hX
      have hAeq : Aset F = univ.filter (fun z => ({z} : Finset α) ∉ F) := rfl
      have haO : a ∉ (univ \ {a, b} : Finset α) := by simp
      rw [hAeq]
      conv_lhs => rw [hsplit]
      rw [filter_insert, filter_insert, if_pos haA]
      by_cases hb1 : ({b} : Finset α) ∈ F
      · have h1 : a ∉ (univ \ {a, b}).filter (fun z => ({z} : Finset α) ∉ F) :=
          fun h => haO (mem_of_mem_filter a h)
        rw [if_neg (not_not.2 hb1), if_pos (hbH.1 hb1), card_insert_of_notMem h1, hO]
        push_cast; ring
      · have h1 : a ∉ insert b ((univ \ {a, b}).filter (fun z => ({z} : Finset α) ∉ F)) := by
          rw [mem_insert, not_or]; exact ⟨hab, fun h => haO (mem_of_mem_filter a h)⟩
        have h2 : b ∉ (univ \ {a, b}).filter (fun z => ({z} : Finset α) ∉ F) :=
          fun h => hnb (mem_of_mem_filter b h)
        rw [if_pos hb1, if_neg (fun h => hb1 (hbH.2 h)), card_insert_of_notMem h1, card_insert_of_notMem h2, hO]
        push_cast; ring
    -- |B_a(F)|
    have hB : ((Bset F a).card : ℚ) = 1 + (((slAB a b F).inf id).card : ℚ) := by
      have hBeq : Bset F a = C.erase a := by
        ext y; rw [mem_Bset, mem_erase, hmemC]
      have hinf : (slAB a b F).inf id = C \ {a, b} := by
        ext z
        rw [mem_inf_id, mem_sdiff, hmemC]
        simp only [slAB, mem_image, mem_filter, forall_exists_index, and_imp]
        constructor
        · intro h
          have hzO := h _ univ hu (mem_univ a) (mem_univ b) rfl
          refine ⟨fun X hX hax => ?_, (mem_sdiff.1 hzO).2⟩
          exact (mem_sdiff.1 (h _ X hX hax (himp X hX hax) rfl)).1
        · rintro ⟨h, hz⟩ T X hX hax _ rfl
          exact mem_sdiff.2 ⟨h X hX hax, hz⟩
      have hsub : ({a, b} : Finset α) ⊆ C := by
        intro z hz
        rcases mem_insert.1 hz with rfl | hz
        · exact haC
        · rw [mem_singleton.1 hz]; exact hbC
      have hcard : (C \ {a, b}).card = C.card - 2 := by
        rw [card_sdiff_of_subset hsub, card_pair hab]
      have hC2 : 2 ≤ C.card := by
        have := card_le_card hsub; rw [card_pair hab] at this; exact this
      rw [hBeq, card_erase_of_mem haC, hinf, hcard]
      have : C.card - 1 = 1 + (C.card - 2) := by omega
      rw [this]; push_cast; ring
    rw [hA, hB]

end D24


/-! ## Lemma D5 (Möbius step of the exact formula)

Plain-language reading. For a family `K` of subsets of a finite type `β` (in Theorem D, β = O = [n] ∖ {0, 1}):
`mooreSub K` = the Moore families `G ⊆ K` (∩-closed, containing `univ`); `muK K` = their number μ(K);
`nuK K` = ν(K) = Σ_{G ∈ mooreSub K} 1/(1 + |∩G|) (∩G = `G.inf id`). Main theorem `nuK_eq`:
ν(K) = Σ_{S ⊆ β} (−1)^{|S|}/(|S| + 1) · μ(K ∩ ↑S), with K ∩ ↑S = `K.filter (S ⊆ ·)`.
The key identity is Σ_{S ⊆ B} (−1)^{|S|}/(|S| + 1) = 1/(|B| + 1) (`sum_powerset_alt_div`). -/

section D5
variable {β : Type*} [DecidableEq β] [Fintype β]

/-- Moore subfamilies of `K`. -/
def mooreSub (K : Finset (Finset β)) : Finset (Finset (Finset β)) :=
  K.powerset.filter (fun G => InterClosed G ∧ (univ : Finset β) ∈ G)

/-- μ(K). -/
def muK (K : Finset (Finset β)) : ℕ := (mooreSub K).card

/-- ν(K). -/
def nuK (K : Finset (Finset β)) : ℚ := ∑ G ∈ mooreSub K, 1 / (1 + ((G.inf id).card : ℚ))

omit [DecidableEq β] [Fintype β] in
lemma alt_choose_div (m : ℕ) :
    ∑ i ∈ range (m + 1), ((-1 : ℚ) ^ i * (m.choose i : ℚ) / ((i : ℚ) + 1)) = 1 / ((m : ℚ) + 1) := by
  have hm : ((m : ℚ) + 1) ≠ 0 := by positivity
  have key : ∀ i, (m.choose i : ℚ) / ((i : ℚ) + 1) = ((m + 1).choose (i + 1) : ℚ) / ((m : ℚ) + 1) := by
    intro i
    have h := Nat.add_one_mul_choose_eq m i
    have hi : ((i : ℚ) + 1) ≠ 0 := by positivity
    rw [div_eq_div_iff hi hm]
    have h' : ((m : ℚ) + 1) * (m.choose i : ℚ) = ((m + 1).choose (i + 1) : ℚ) * ((i : ℚ) + 1) := by
      exact_mod_cast h
    linarith
  have halt : ∑ j ∈ range (m + 1 + 1), ((-1 : ℚ) ^ j * ((m + 1).choose j : ℚ)) = 0 := by
    have := Int.alternating_sum_range_choose_of_ne (n := m + 1) (Nat.succ_ne_zero m)
    exact_mod_cast this
  rw [sum_range_succ'] at halt
  simp only [pow_succ, mul_neg, mul_one, neg_mul, sum_neg_distrib, pow_zero, Nat.choose_zero_right,
    Nat.cast_one] at halt
  have hsum : ∑ i ∈ range (m + 1), ((-1 : ℚ) ^ i * ((m + 1).choose (i + 1) : ℚ)) = 1 := by linarith
  calc ∑ i ∈ range (m + 1), ((-1 : ℚ) ^ i * (m.choose i : ℚ) / ((i : ℚ) + 1))
      = ∑ i ∈ range (m + 1), ((-1 : ℚ) ^ i * ((m + 1).choose (i + 1) : ℚ)) / ((m : ℚ) + 1) := by
        refine sum_congr rfl (fun i _ => ?_)
        rw [mul_div_assoc, key i, mul_div_assoc]
    _ = 1 / ((m : ℚ) + 1) := by rw [← Finset.sum_div, hsum]

omit [Fintype β] in
lemma sum_powerset_alt_div (B : Finset β) :
    ∑ S ∈ B.powerset, ((-1 : ℚ) ^ S.card / ((S.card : ℚ) + 1)) = 1 / ((B.card : ℚ) + 1) := by
  rw [sum_powerset_apply_card (fun m => (-1 : ℚ) ^ m / ((m : ℚ) + 1)), ← alt_choose_div]
  refine sum_congr rfl (fun i _ => ?_)
  rw [nsmul_eq_mul]; ring

/-- **Lemma D5.** -/
theorem nuK_eq (K : Finset (Finset β)) :
    nuK K = ∑ S : Finset β,
      ((-1 : ℚ) ^ S.card / ((S.card : ℚ) + 1)) * (muK (K.filter (fun X => S ⊆ X)) : ℚ) := by
  unfold nuK muK
  have h1 : ∀ G ∈ mooreSub K, 1 / (1 + ((G.inf id).card : ℚ)) =
      ∑ S : Finset β, if S ⊆ G.inf id then ((-1 : ℚ) ^ S.card / ((S.card : ℚ) + 1)) else 0 := by
    intro G _
    rw [← sum_filter, add_comm, ← sum_powerset_alt_div]
    refine sum_congr ?_ (fun _ _ => rfl)
    ext S; simp [mem_powerset]
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl (fun S _ => ?_)
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  congr 2
  congr 1
  ext G
  simp only [mooreSub, mem_filter, mem_powerset, Finset.le_inf_iff, id]
  constructor
  · rintro ⟨⟨hGK, hM⟩, hS⟩
    exact ⟨fun X hX => mem_filter.2 ⟨hGK hX, hS X hX⟩, hM⟩
  · rintro ⟨hGK, hM⟩
    exact ⟨⟨fun X hX => (mem_filter.1 (hGK hX)).1, hM⟩, fun X hX => (mem_filter.1 (hGK hX)).2⟩

end D5


/-! ## Theorem D: the exact formula for the non-T1 count (assembly of Lemmas D1–D5)

Plain-language reading. Fix a ≠ b in α and O = α ∖ {a, b} (`univ \ {a, b}`).
* `mooreSubU U K` = families G ⊆ K that are ∩-closed and contain U; `muU U K` = their number; `nuU U K` =
  Σ_G 1/(1 + |∩G|). For K a family of subsets of O and U = O these are μ(K) and ν(K) of Lemma D5 for Moore families
  on the (n − 2)-point set O; `nuU_eq` is Lemma D5 in this form (same proof as `nuK_eq`).
* `KK a b D` = K(D) = {T ⊆ O : X ∩ T ∈ D for every X ∈ D}.
* `Pfam a b` = ∩-closed families P of subsets of O with ∅ ∈ P (the possible slices F00);
  `Hfam a b P` = ∩-closed families H ⊆ K(P) (H = ∅ allowed).
* `sP a b P` = #{z ∈ O : {z} ∉ P}.
Main theorems:
* `Wsum_eq_formula` (Lemmas D2–D4): W(a, b) = Σ_{P ∈ Pfam} Σ_{H ∈ Hfam P} ν_O(K(P) ∩ K(H)) / (1 + s(P) + [∅ ∉ H]);
* `card_NonT1E_eq_formula` (Theorem D): with n = |α|, the number of non-T1 Moore families on α containing ∅ is
  n(n−1) · Σ_P Σ_H 1/(1 + s(P) + [∅ ∉ H]) · Σ_{S ⊆ O} (−1)^{|S|}/(|S|+1) · μ_O(K(P) ∩ K(H) ∩ ↑S).
  This is the formula evaluated by scripts/nonT1_count*.py, which in addition sums over S_{n−2}-orbit representatives
  of P (not formalized) and reads μ_O from a table of Moore families on n − 2 points. -/

section DFormula
variable {α : Type*} [DecidableEq α] [Fintype α]

/-- Families `G ⊆ K`, ∩-closed, with top element `U ∈ G`. -/
def mooreSubU (U : Finset α) (K : Finset (Finset α)) : Finset (Finset (Finset α)) :=
  K.powerset.filter (fun G => InterClosed G ∧ U ∈ G)

/-- μ_U(K). -/
def muU (U : Finset α) (K : Finset (Finset α)) : ℕ := (mooreSubU U K).card

/-- ν_U(K). -/
def nuU (U : Finset α) (K : Finset (Finset α)) : ℚ :=
  ∑ G ∈ mooreSubU U K, 1 / (1 + ((G.inf id).card : ℚ))

/-- Lemma D5 with an arbitrary top element `U`. -/
theorem nuU_eq (U : Finset α) (K : Finset (Finset α)) :
    nuU U K = ∑ S : Finset α,
      ((-1 : ℚ) ^ S.card / ((S.card : ℚ) + 1)) * (muU U (K.filter (fun X => S ⊆ X)) : ℚ) := by
  unfold nuU muU
  have h1 : ∀ G ∈ mooreSubU U K, 1 / (1 + ((G.inf id).card : ℚ)) =
      ∑ S : Finset α, if S ⊆ G.inf id then ((-1 : ℚ) ^ S.card / ((S.card : ℚ) + 1)) else 0 := by
    intro G _
    rw [← sum_filter, add_comm, ← sum_powerset_alt_div]
    refine sum_congr ?_ (fun _ _ => rfl)
    ext S; simp [mem_powerset]
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl (fun S _ => ?_)
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  congr 2
  congr 1
  ext G
  simp only [mooreSubU, mem_filter, mem_powerset, Finset.le_inf_iff, id]
  constructor
  · rintro ⟨⟨hGK, hM⟩, hS⟩
    exact ⟨fun X hX => mem_filter.2 ⟨hGK hX, hS X hX⟩, hM⟩
  · rintro ⟨hGK, hM⟩
    exact ⟨⟨fun X hX => (mem_filter.1 (hGK hX)).1, hM⟩, fun X hX => (mem_filter.1 (hGK hX)).2⟩

/-- K(D) = {T ⊆ O : X ∩ T ∈ D for all X ∈ D}. -/
def KK (a b : α) (D : Finset (Finset α)) : Finset (Finset α) :=
  (univ \ {a, b}).powerset.filter (fun T => ∀ X ∈ D, X ∩ T ∈ D)

/-- The possible slices F00: ∩-closed families of subsets of O containing ∅. -/
def Pfam (a b : α) : Finset (Finset (Finset α)) :=
  (univ \ {a, b}).powerset.powerset.filter (fun P => InterClosed P ∧ (∅ : Finset α) ∈ P)

/-- The possible slices H for a given P: ∩-closed families inside K(P). -/
def Hfam (a b : α) (P : Finset (Finset α)) : Finset (Finset (Finset α)) :=
  (KK a b P).powerset.filter (fun H => InterClosed H)

/-- s(P) = #{z ∈ O : {z} ∉ P}. -/
def sP (a b : α) (P : Finset (Finset α)) : ℕ :=
  ((univ \ {a, b}).filter (fun z => ({z} : Finset α) ∉ P)).card

lemma sub_O_iff {a b : α} {X : Finset α} : X ⊆ univ \ {a, b} ↔ a ∉ X ∧ b ∉ X := by
  constructor
  · intro h
    refine ⟨fun ha => ?_, fun hb => ?_⟩
    · have := h ha; simp at this
    · have := h hb; simp at this
  · rintro ⟨ha, hb⟩ z hz
    simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or]
    exact ⟨fun e => ha (e ▸ hz), fun e => hb (e ▸ hz)⟩

/-- **Lemmas D2–D4**, regrouped: W(a, b) = Σ_P Σ_H ν_O(K(P) ∩ K(H)) / (1 + s(P) + [∅ ∉ H]). -/
theorem Wsum_eq_formula (a b : α) (hab : a ≠ b) :
    Wsum a b = ∑ P ∈ Pfam a b, ∑ H ∈ Hfam a b P,
      (1 / (1 + (sP a b P : ℚ) + (if (∅ : Finset α) ∈ H then 0 else 1))) *
        nuU (univ \ {a, b}) (KK a b P ∩ KK a b H) := by
  rw [Wsum_eq_slices a b hab]
  have hPfam : ∀ P H G : Finset (Finset α), TripleOK a b P H G → P ∈ Pfam a b := by
    intro P H G h
    obtain ⟨hP, -, -, hiP, heP, -⟩ := h
    simp only [Pfam, mem_filter, mem_powerset]
    refine ⟨?_, hiP, heP⟩
    intro X hX
    exact mem_powerset.2 (sub_O_iff.2 (hP X hX))
  have hmem1 : ∀ t : Finset (Finset α) × Finset (Finset α) × Finset (Finset α),
      t ∈ univ.filter (fun t : Finset (Finset α) × Finset (Finset α) × Finset (Finset α) =>
        TripleOK a b t.1 t.2.1 t.2.2) ↔
      t.1 ∈ Pfam a b ∧ t.2 ∈ univ.filter (fun q : Finset (Finset α) × Finset (Finset α) =>
        TripleOK a b t.1 q.1 q.2) := by
    rintro ⟨P, H, G⟩
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨hPfam P H G h, h⟩, fun h => h.2⟩
  have e1 := sum_finset_product'
    (univ.filter (fun t : Finset (Finset α) × Finset (Finset α) × Finset (Finset α) => TripleOK a b t.1 t.2.1 t.2.2))
    (Pfam a b) (fun P => univ.filter (fun q : Finset (Finset α) × Finset (Finset α) => TripleOK a b P q.1 q.2)) hmem1 (f := fun (P : Finset (Finset α)) (q : Finset (Finset α) × Finset (Finset α)) => wSlice a b P q.1 q.2)
  beta_reduce at e1
  rw [e1]
  refine sum_congr rfl (fun P hP => ?_)
  have hmem2 : ∀ q : Finset (Finset α) × Finset (Finset α),
      q ∈ univ.filter (fun q : Finset (Finset α) × Finset (Finset α) => TripleOK a b P q.1 q.2) ↔
      q.1 ∈ Hfam a b P ∧ q.2 ∈ mooreSubU (univ \ {a, b}) (KK a b P ∩ KK a b q.1) := by
    rintro ⟨H, G⟩
    simp only [Pfam, mem_filter, mem_powerset] at hP
    obtain ⟨hPsub, hiP, heP⟩ := hP
    rw [mem_filter]
    simp only [mem_univ, true_and, Hfam, mooreSubU, mem_filter, mem_powerset]
    unfold TripleOK
    constructor
    · rintro ⟨-, hH, hG, -, -, hiH, hiG, hOG, hPH, hPG, hHG⟩
      refine ⟨⟨?_, hiH⟩, ?_, hiG, hOG⟩
      · intro Y hY
        exact mem_filter.2 ⟨mem_powerset.2 (sub_O_iff.2 (hH Y hY)), fun X hX => hPH X hX Y hY⟩
      · intro T hT
        exact mem_inter.2 ⟨mem_filter.2 ⟨mem_powerset.2 (sub_O_iff.2 (hG T hT)), fun X hX => hPG X hX T hT⟩,
          mem_filter.2 ⟨mem_powerset.2 (sub_O_iff.2 (hG T hT)), fun Y hY => hHG Y hY T hT⟩⟩
    · rintro ⟨⟨hHK, hiH⟩, hGK, hiG, hOG⟩
      refine ⟨fun X hX => sub_O_iff.1 (mem_powerset.1 (hPsub hX)), fun Y hY => ?_, fun T hT => ?_,
        hiP, heP, hiH, hiG, hOG, fun X hX Y hY => ?_, fun X hX T hT => ?_, fun Y hY T hT => ?_⟩
      · exact sub_O_iff.1 (mem_powerset.1 (mem_filter.1 (hHK hY)).1)
      · exact sub_O_iff.1 (mem_powerset.1 (mem_filter.1 (mem_inter.1 (hGK hT)).1).1)
      · exact (mem_filter.1 (hHK hY)).2 X hX
      · exact (mem_filter.1 (mem_inter.1 (hGK hT)).1).2 X hX
      · exact (mem_filter.1 (mem_inter.1 (hGK hT)).2).2 Y hY
  have e2 := sum_finset_product'
    (univ.filter (fun q : Finset (Finset α) × Finset (Finset α) => TripleOK a b P q.1 q.2))
    (Hfam a b P) (fun H => mooreSubU (univ \ {a, b}) (KK a b P ∩ KK a b H)) hmem2 (f := fun (H G : Finset (Finset α)) => wSlice a b P H G)
  beta_reduce at e2
  rw [e2]
  refine sum_congr rfl (fun H _ => ?_)
  unfold nuU
  rw [mul_sum]
  refine sum_congr rfl (fun G _ => ?_)
  unfold wSlice sP
  rw [one_div_mul_one_div]

/-- **Theorem D** (exact formula for the non-T1 count). -/
theorem card_NonT1E_eq_formula (a b : α) (hab : a ≠ b) :
    ((NonT1E α).card : ℚ) = ((Fintype.card α * (Fintype.card α - 1) : ℕ) : ℚ) *
      ∑ P ∈ Pfam a b, ∑ H ∈ Hfam a b P,
        (1 / (1 + (sP a b P : ℚ) + (if (∅ : Finset α) ∈ H then 0 else 1))) *
          ∑ S ∈ (univ \ {a, b}).powerset, ((-1 : ℚ) ^ S.card / ((S.card : ℚ) + 1)) *
            (muU (univ \ {a, b}) ((KK a b P ∩ KK a b H).filter (fun X => S ⊆ X)) : ℚ) := by
  rw [card_NonT1E_eq_D1 a b hab, Wsum_eq_formula a b hab]
  congr 1
  refine sum_congr rfl (fun P _ => sum_congr rfl (fun H _ => ?_))
  rw [nuU_eq]
  congr 1
  symm
  refine sum_subset (subset_univ _) (fun S _ hS => ?_)
  have h0 : muU (univ \ {a, b}) ((KK a b P ∩ KK a b H).filter (fun X => S ⊆ X)) = 0 := by
    unfold muU
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro G hG
    simp only [mooreSubU, mem_filter, mem_powerset] at hG
    obtain ⟨hGK, -, hOG⟩ := hG
    exact hS (mem_powerset.2 (mem_filter.1 (hGK hOG)).2)
  rw [h0]; simp

end DFormula


/-! ## The transposition term: exact formula for Fix(τ) (the second input of a(7))

Plain-language reading. Fix a ≠ b, τ = (a b) and O = α ∖ {a, b}. A T1 system F on α fixed by τ is cut into
A = members avoiding a and b, B = {X ∖ {a, b} : X ∈ F, a ∉ X, b ∈ X} (by τ-invariance the same as the trace-{a} slice),
C = {X ∖ {a, b} : X ∈ F, a, b ∈ X}. `glueT a b A B C` is the inverse: X belongs iff X ∖ {a, b} lies in A, B, B or C
according as X ∩ {a, b} is ∅, {b}, {a} or {a, b}.
* `Afam a b`: families A of subsets of O that are ∩-closed and contain ∅ and every singleton of O (T1 systems on O);
* `BfamT A`: families B ⊆ A that are ∩-closed and contain ∅;
* the C are the ∩-closed C ⊆ K(A) ∩ K(B) containing O (`mooreSubU O (KK a b A ∩ KK a b B)`, as in Theorem D).
Main theorem `card_fixed_swap_eq`: #{T1 systems F on α with (a b)·F = F} = Σ_{A ∈ Afam} Σ_{B ∈ BfamT A} μ_O(K(A) ∩ K(B)).
This is the formula evaluated by scripts/fix_tau_table.py and scripts/fix_tau_orbits.py, giving
Fix_7(τ) = 230975170640784 (results/a7.md). -/

section FixFormula
open Pointwise
variable {α : Type*} [DecidableEq α] [Fintype α]

/-- T1 systems on O = α ∖ {a, b}, as families of subsets of α avoiding a and b. -/
def Afam (a b : α) : Finset (Finset (Finset α)) :=
  (univ \ {a, b}).powerset.powerset.filter
    (fun A => InterClosed A ∧ (∅ : Finset α) ∈ A ∧ ∀ z ∈ (univ \ {a, b} : Finset α), ({z} : Finset α) ∈ A)

/-- The possible middle slices B for a given A: ∩-closed, ∅ ∈ B, B ⊆ A. -/
def BfamT (A : Finset (Finset α)) : Finset (Finset (Finset α)) :=
  A.powerset.filter (fun B => InterClosed B ∧ (∅ : Finset α) ∈ B)

/-- Members of F with trace {b} on {a, b}, with a and b removed. -/
def slB' (a b : α) (F : Finset (Finset α)) : Finset (Finset α) :=
  (F.filter (fun X => a ∉ X ∧ b ∈ X)).image (fun X => X \ {a, b})

/-- The τ-invariant family with slices A (trace ∅), B (traces {b} and {a}), C (trace {a, b}). -/
def glueT (a b : α) (A B C : Finset (Finset α)) : Finset (Finset α) :=
  univ.filter (fun X => (a ∉ X ∧ b ∉ X ∧ X \ {a, b} ∈ A) ∨ (a ∉ X ∧ b ∈ X ∧ X \ {a, b} ∈ B) ∨
    (a ∈ X ∧ b ∉ X ∧ X \ {a, b} ∈ B) ∨ (a ∈ X ∧ b ∈ X ∧ X \ {a, b} ∈ C))

/-- The triples (A, B, C). -/
def FixTriples (a b : α) : Finset (Finset (Finset α) × Finset (Finset α) × Finset (Finset α)) :=
  univ.filter (fun t => t.1 ∈ Afam a b ∧ t.2.1 ∈ BfamT t.1 ∧
    t.2.2 ∈ mooreSubU (univ \ {a, b}) (KK a b t.1 ∩ KK a b t.2.1))

lemma glueT_mem {a b : α} {A B C : Finset (Finset α)} {X : Finset α} :
    X ∈ glueT a b A B C ↔ (a ∉ X ∧ b ∉ X ∧ X \ {a, b} ∈ A) ∨ (a ∉ X ∧ b ∈ X ∧ X \ {a, b} ∈ B) ∨
      (a ∈ X ∧ b ∉ X ∧ X \ {a, b} ∈ B) ∨ (a ∈ X ∧ b ∈ X ∧ X \ {a, b} ∈ C) := by
  simp only [glueT, mem_filter, mem_univ, true_and]

lemma swap_smul_mem_leftT (a b : α) (X : Finset α) : a ∈ Equiv.swap a b • X ↔ b ∈ X := by
  rw [mem_swap_smul, Equiv.swap_apply_left]

lemma swap_smul_mem_rightT (a b : α) (X : Finset α) : b ∈ Equiv.swap a b • X ↔ a ∈ X := by
  rw [mem_swap_smul, Equiv.swap_apply_right]

lemma swap_smul_sdiff_pairT (a b : α) (X : Finset α) : (Equiv.swap a b • X) \ {a, b} = X \ {a, b} := by
  ext x
  simp only [mem_sdiff, mem_insert, mem_singleton, not_or]
  constructor
  · rintro ⟨h, hxa, hxb⟩
    rw [mem_swap_smul, Equiv.swap_apply_of_ne_of_ne hxa hxb] at h; exact ⟨h, hxa, hxb⟩
  · rintro ⟨h, hxa, hxb⟩
    rw [mem_swap_smul, Equiv.swap_apply_of_ne_of_ne hxa hxb]; exact ⟨h, hxa, hxb⟩

omit [Fintype α] in
lemma sdiff_pair_selfT {a b : α} {X : Finset α} (ha : a ∉ X) (hb : b ∉ X) : X \ {a, b} = X := by
  ext z; simp only [mem_sdiff, mem_insert, mem_singleton]
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, ?_⟩
    rintro (rfl | rfl)
    · exact ha h
    · exact hb h

omit [Fintype α] in
lemma eq_of_sdiff_pairT {a b : α} {X Y : Finset α} (h : X \ {a, b} = Y \ {a, b})
    (ha : a ∈ X ↔ a ∈ Y) (hb : b ∈ X ↔ b ∈ Y) : X = Y := by
  ext z
  by_cases hza : z = a
  · rw [hza]; exact ha
  by_cases hzb : z = b
  · rw [hzb]; exact hb
  have : z ∈ X \ {a, b} ↔ z ∈ Y \ {a, b} := by rw [h]
  simpa [hza, hzb] using this

omit [Fintype α] in
lemma insert_sdiff_pairT {a b : α} {T : Finset α} (ha : a ∉ T) (hb : b ∉ T) : insert b T \ {a, b} = T := by
  ext z; simp only [mem_sdiff, mem_insert, mem_singleton]
  constructor
  · rintro ⟨rfl | h, h'⟩
    · exact absurd (Or.inr rfl) h'
    · exact h
  · intro h
    refine ⟨Or.inr h, ?_⟩
    rintro (rfl | rfl)
    · exact ha h
    · exact hb h

/-- **Exact formula for the transposition term**: Fix(τ) = Σ_{A ∈ Afam} Σ_{B ∈ BfamT A} μ_O(K(A) ∩ K(B)). -/
theorem card_fixed_swap_eq (a b : α) (hab : a ≠ b) :
    ((T1Fam α).filter (fun F => Equiv.swap a b • F = F)).card =
      ∑ A ∈ Afam a b, ∑ B ∈ BfamT A, muU (univ \ {a, b}) (KK a b A ∩ KK a b B) := by
  have hbij : ((T1Fam α).filter (fun F => Equiv.swap a b • F = F)).card = (FixTriples a b).card := by
    refine card_nbij' (fun F => (sl0 a b F, slB' a b F, slAB a b F)) (fun t => glueT a b t.1 t.2.1 t.2.2)
      ?_ ?_ ?_ ?_
    · -- the slices of a τ-fixed T1 system form an admissible triple
      intro F hF
      have hF' := mem_coe.1 hF
      simp only [T1Fam, mem_filter, mem_univ, true_and] at hF'
      obtain ⟨⟨hi, hu, he, hs⟩, hfix⟩ := hF'
      have hτ : ∀ X ∈ F, Equiv.swap a b • X ∈ F := by
        intro X hX
        have := (smul_mem_smul_finset_iff (Equiv.swap a b)).2 hX
        rwa [hfix] at this
      rw [mem_coe]
      simp only [FixTriples, mem_filter, mem_univ, true_and]
      refine ⟨?_, ?_, ?_⟩
      · simp only [Afam, mem_filter, mem_powerset]
        refine ⟨?_, ?_, mem_filter.2 ⟨he, notMem_empty a, notMem_empty b⟩, ?_⟩
        · intro X hX
          exact mem_powerset.2 (sub_O_iff.2 (mem_filter.1 hX).2)
        · intro X hX Y hY
          have h1 := mem_filter.1 hX; have h2 := mem_filter.1 hY
          exact mem_filter.2 ⟨hi _ h1.1 _ h2.1, fun h => h1.2.1 (mem_inter.1 h).1,
            fun h => h1.2.2 (mem_inter.1 h).1⟩
        · intro z hz
          simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at hz
          exact mem_filter.2 ⟨hs z, fun h => hz.1 (mem_singleton.1 h).symm,
            fun h => hz.2 (mem_singleton.1 h).symm⟩
      · simp only [BfamT, mem_filter, mem_powerset]
        refine ⟨?_, ?_, ?_⟩
        · intro Y hY
          obtain ⟨X, hX, rfl⟩ := mem_image.1 hY
          have h := mem_filter.1 hX
          have heq : X ∩ (Equiv.swap a b • X) = X \ {a, b} := by
            ext z
            rw [mem_inter, mem_swap_smul, mem_sdiff, mem_insert, mem_singleton, not_or]
            by_cases hza : z = a
            · rw [hza, Equiv.swap_apply_left]; simp [h.2.1]
            · by_cases hzb : z = b
              · rw [hzb, Equiv.swap_apply_right]; simp [h.2.1]
              · rw [Equiv.swap_apply_of_ne_of_ne hza hzb]; simp [hza, hzb]
          have hm : X \ {a, b} ∈ F := heq ▸ hi _ h.1 _ (hτ X h.1)
          exact mem_filter.2 ⟨hm, by simp, by simp⟩
        · intro Y hY Y' hY'
          obtain ⟨X, hX, rfl⟩ := mem_image.1 hY
          obtain ⟨X', hX', rfl⟩ := mem_image.1 hY'
          have h1 := mem_filter.1 hX; have h2 := mem_filter.1 hX'
          exact mem_image.2 ⟨X ∩ X', mem_filter.2 ⟨hi _ h1.1 _ h2.1, fun h => h1.2.1 (mem_inter.1 h).1,
            mem_inter.2 ⟨h1.2.2, h2.2.2⟩⟩, inter_sdiff_pair X X' a b⟩
        · refine mem_image.2 ⟨{b}, mem_filter.2 ⟨hs b, fun h => hab (mem_singleton.1 h), mem_singleton_self b⟩, ?_⟩
          exact sdiff_eq_empty_iff_subset.2 (by simp)
      · simp only [mooreSubU, mem_filter, mem_powerset]
        refine ⟨?_, ?_, mem_image.2 ⟨univ, mem_filter.2 ⟨hu, mem_univ a, mem_univ b⟩, rfl⟩⟩
        · intro T hT
          obtain ⟨X', hX', rfl⟩ := mem_image.1 hT
          have h2 := mem_filter.1 hX'
          have hTO : X' \ {a, b} ∈ (univ \ {a, b} : Finset α).powerset :=
            mem_powerset.2 (sub_O_iff.2 ⟨by simp, by simp⟩)
          refine mem_inter.2 ⟨mem_filter.2 ⟨hTO, fun X hX => ?_⟩, mem_filter.2 ⟨hTO, fun Y hY => ?_⟩⟩
          · have h1 := mem_filter.1 hX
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
          · obtain ⟨X, hX, rfl⟩ := mem_image.1 hY
            have h1 := mem_filter.1 hX
            rw [← inter_sdiff_pair]
            exact mem_image.2 ⟨X ∩ X', mem_filter.2 ⟨hi _ h1.1 _ h2.1, fun h => h1.2.1 (mem_inter.1 h).1,
              mem_inter.2 ⟨h1.2.2, h2.2.2⟩⟩, rfl⟩
        · intro T hT T' hT'
          obtain ⟨X, hX, rfl⟩ := mem_image.1 hT
          obtain ⟨X', hX', rfl⟩ := mem_image.1 hT'
          have h1 := mem_filter.1 hX; have h2 := mem_filter.1 hX'
          exact mem_image.2 ⟨X ∩ X', mem_filter.2 ⟨hi _ h1.1 _ h2.1, mem_inter.2 ⟨h1.2.1, h2.2.1⟩,
            mem_inter.2 ⟨h1.2.2, h2.2.2⟩⟩, inter_sdiff_pair X X' a b⟩
    · -- a glued admissible triple is a τ-fixed T1 system
      rintro ⟨A, B, C⟩ ht
      have ht' := mem_coe.1 ht
      simp only [FixTriples, Afam, BfamT, mooreSubU, mem_filter, mem_univ, true_and, mem_powerset] at ht'
      obtain ⟨⟨-, hiA, heA, hsA⟩, ⟨hBsub, hiB, heB⟩, hCK, hiC, hOC⟩ := ht'
      have hAB : ∀ X ∈ A, ∀ Y ∈ B, X ∩ Y ∈ A := fun X hX Y hY => hiA X hX Y (hBsub hY)
      have hBA : ∀ X ∈ B, ∀ Y ∈ A, X ∩ Y ∈ A := fun X hX Y hY => hiA X (hBsub hX) Y hY
      have hBB' : ∀ X ∈ B, ∀ Y ∈ B, X ∩ Y ∈ A := fun X hX Y hY => hBsub (hiB X hX Y hY)
      have hAC : ∀ X ∈ A, ∀ T ∈ C, X ∩ T ∈ A := fun X hX T hT =>
        (mem_filter.1 (mem_inter.1 (hCK hT)).1).2 X hX
      have hCA : ∀ T ∈ C, ∀ X ∈ A, T ∩ X ∈ A := fun T hT X hX => by
        rw [inter_comm]; exact hAC X hX T hT
      have hBC : ∀ Y ∈ B, ∀ T ∈ C, Y ∩ T ∈ B := fun Y hY T hT =>
        (mem_filter.1 (mem_inter.1 (hCK hT)).2).2 Y hY
      have hCB : ∀ T ∈ C, ∀ Y ∈ B, T ∩ Y ∈ B := fun T hT Y hY => by
        rw [inter_comm]; exact hBC Y hY T hT
      rw [mem_coe]
      simp only [T1Fam, mem_filter, mem_univ, true_and]
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · intro X hX Y hY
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
      · rw [glueT_mem]
        exact Or.inr (Or.inr (Or.inr ⟨mem_univ a, mem_univ b, hOC⟩))
      · rw [glueT_mem, empty_sdiff]
        exact Or.inl ⟨notMem_empty a, notMem_empty b, heA⟩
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
          · refine Or.inl ⟨fun h => hia (mem_singleton.1 h).symm, fun h => hib (mem_singleton.1 h).symm, ?_⟩
            rw [sdiff_pair_selfT (fun h => hia (mem_singleton.1 h).symm) (fun h => hib (mem_singleton.1 h).symm)]
            exact hsA i (by simp [hia, hib])
      · ext X
        rw [← Finset.inv_smul_mem_iff, Equiv.swap_inv, glueT_mem, glueT_mem, swap_smul_mem_leftT,
          swap_smul_mem_rightT, swap_smul_sdiff_pairT]
        tauto
    · -- glue ∘ slices = id on τ-fixed T1 systems
      intro F hF
      have hF' := mem_coe.1 hF
      simp only [T1Fam, mem_filter, mem_univ, true_and] at hF'
      obtain ⟨-, hfix⟩ := hF'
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
    · -- slices ∘ glue = id on admissible triples
      rintro ⟨A, B, C⟩ ht
      have ht' := mem_coe.1 ht
      simp only [FixTriples, Afam, BfamT, mooreSubU, mem_filter, mem_univ, true_and, mem_powerset] at ht'
      obtain ⟨⟨hAsub, -, -, -⟩, ⟨hBsub, -, -⟩, hCK, -, -⟩ := ht'
      have hAav : ∀ X ∈ A, a ∉ X ∧ b ∉ X := fun X hX => sub_O_iff.1 (mem_powerset.1 (hAsub hX))
      have hBav : ∀ X ∈ B, a ∉ X ∧ b ∉ X := fun X hX => hAav X (hBsub hX)
      have hCav : ∀ X ∈ C, a ∉ X ∧ b ∉ X := fun X hX =>
        sub_O_iff.1 (mem_powerset.1 (mem_filter.1 (mem_inter.1 (hCK hX)).1).1)
      simp only [Prod.mk.injEq]
      refine ⟨?_, ?_, ?_⟩
      · ext X
        simp only [sl0, mem_filter, glueT_mem]
        constructor
        · rintro ⟨h | h | h | h, ha, hb⟩
          · rw [sdiff_pair_selfT ha hb] at h; exact h.2.2
          · exact absurd h.2.1 hb
          · exact absurd h.1 ha
          · exact absurd h.1 ha
        · intro hX
          have hav := hAav X hX
          exact ⟨Or.inl ⟨hav.1, hav.2, by rw [sdiff_pair_selfT hav.1 hav.2]; exact hX⟩, hav.1, hav.2⟩
      · ext Y
        simp only [slB', mem_image, mem_filter, glueT_mem]
        constructor
        · rintro ⟨X, ⟨h | h | h | h, ha, hb⟩, rfl⟩
          · exact absurd hb h.2.1
          · exact h.2.2
          · exact absurd h.1 ha
          · exact absurd h.1 ha
        · intro hY
          have hav := hBav Y hY
          have hna : a ∉ insert b Y := by rw [mem_insert, not_or]; exact ⟨hab, hav.1⟩
          refine ⟨insert b Y, ⟨Or.inr (Or.inl ⟨hna, mem_insert_self b Y, ?_⟩), hna, mem_insert_self b Y⟩,
            insert_sdiff_pairT hav.1 hav.2⟩
          rw [insert_sdiff_pairT hav.1 hav.2]; exact hY
      · ext T
        simp only [slAB, mem_image, mem_filter, glueT_mem]
        constructor
        · rintro ⟨X, ⟨h | h | h | h, ha, hb⟩, rfl⟩
          · exact absurd ha h.1
          · exact absurd ha h.1
          · exact absurd hb h.2.1
          · exact h.2.2
        · intro hT
          have hav := hCav T hT
          refine ⟨insert a (insert b T), ⟨Or.inr (Or.inr (Or.inr ⟨mem_insert_self a _,
            mem_insert_of_mem (mem_insert_self b T), ?_⟩)), mem_insert_self a _,
            mem_insert_of_mem (mem_insert_self b T)⟩, insert_insert_sdiff' hav.1 hav.2⟩
          rw [insert_insert_sdiff' hav.1 hav.2]; exact hT
  rw [hbij, card_eq_sum_ones]
  have e1 := sum_finset_product' (FixTriples a b) (Afam a b)
    (fun A => univ.filter (fun q : Finset (Finset α) × Finset (Finset α) =>
      q.1 ∈ BfamT A ∧ q.2 ∈ mooreSubU (univ \ {a, b}) (KK a b A ∩ KK a b q.1)))
    (by rintro ⟨A, B, C⟩; simp only [FixTriples, mem_filter, mem_univ, true_and])
    (f := fun (_ : Finset (Finset α)) (_ : Finset (Finset α) × Finset (Finset α)) => (1 : ℕ))
  rw [e1]
  refine sum_congr rfl (fun A _ => ?_)
  have e2 := sum_finset_product'
    (univ.filter (fun q : Finset (Finset α) × Finset (Finset α) =>
      q.1 ∈ BfamT A ∧ q.2 ∈ mooreSubU (univ \ {a, b}) (KK a b A ∩ KK a b q.1)))
    (BfamT A) (fun B => mooreSubU (univ \ {a, b}) (KK a b A ∩ KK a b B))
    (by rintro ⟨B, C⟩; simp only [mem_filter, mem_univ, true_and])
    (f := fun (_ _ : Finset (Finset α)) => (1 : ℕ))
  rw [e2]
  refine sum_congr rfl (fun B _ => ?_)
  rw [muU, card_eq_sum_ones]

end FixFormula


end Davis
