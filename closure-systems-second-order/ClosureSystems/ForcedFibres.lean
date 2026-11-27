import ClosureSystems.BlockIndependent

/-!
# The fibres of the irreducible-generator map on an arbitrary partial pool

Plain reading. A site is strictly forced by A if its strict supermembers in A are nonempty
and their intersection is the site. On any finite pool C, the families with irreducible
generators A are precisely A with arbitrary forced sites of C added, provided A is
intersection-independent. The witnesses for a further forced site can themselves include
added sites. Empty families, the full ground set, and pools missing intersections are allowed.
-/

open Finset
open BlockIndependent

namespace ForcedFibres

variable {α : Type*} [Fintype α] [DecidableEq α]
abbrev Family (α : Type*) := Finset (Finset α)

def ForcedAt (A : Family α) (X : Finset α) : Prop :=
  (above A X).Nonempty ∧ (above A X).inf id = X

instance (A : Family α) (X : Finset α) : Decidable (ForcedAt A X) := by
  unfold ForcedAt
  infer_instance

def forcedSites (C A : Family α) : Family α := C.filter (ForcedAt A)

omit [Fintype α] in
private lemma mem_above {A : Family α} {X Y : Finset α} :
    Y ∈ above A X ↔ Y ∈ A ∧ X ⊂ Y := mem_filter

private lemma below_above_inf (A : Family α) (X : Finset α) :
    X ⊆ (above A X).inf id :=
  subset_inf_of_forall fun _ h => (mem_above.mp h).2.1

theorem forced_mono {A T : Family α} {X : Finset α} (hAT : A ⊆ T)
    (hf : ForcedAt A X) : ForcedAt T X := by
  have hle : above A X ⊆ above T X := fun _ hy =>
    mem_above.mpr ⟨hAT (mem_above.mp hy).1, (mem_above.mp hy).2⟩
  refine ⟨hf.1.mono hle, Subset.antisymm ?_ (below_above_inf T X)⟩
  conv_rhs => rw [← hf.2]
  exact subset_inf_of_forall fun _ h => inf_subset_of_mem (hle h)

/-- Nonempty strict representations survive substitution, even for X outside the pool. -/
theorem forced_fill_iff {C A T : Family α} (hAT : A ⊆ T)
    (hTA : T ⊆ A ∪ forcedSites C A) (X : Finset α) :
    ForcedAt T X ↔ ForcedAt A X := by
  refine ⟨?_, forced_mono hAT⟩
  intro hf
  have expand : ∀ Y ∈ above T X, (above A X).Nonempty ∧ (above A X).inf id ⊆ Y := by
    intro Y hY
    obtain ⟨hy, hxy⟩ := mem_above.mp hY
    rcases mem_union.mp (hTA hy) with ha | hforced
    · have hmem := mem_above.mpr ⟨ha, hxy⟩
      exact ⟨⟨Y, hmem⟩, inf_subset_of_mem hmem⟩
    · have hrep := (mem_filter.mp hforced).2
      have hle : above A Y ⊆ above A X := by
        intro Z hZ
        exact mem_above.mpr ⟨(mem_above.mp hZ).1, hxy.trans (mem_above.mp hZ).2⟩
      refine ⟨hrep.1.mono hle, ?_⟩
      conv_rhs => rw [← hrep.2]
      exact subset_inf_of_forall fun _ hz => inf_subset_of_mem (hle hz)
  obtain ⟨Y, hy⟩ := hf.1
  refine ⟨(expand Y hy).1, Subset.antisymm ?_ (below_above_inf A X)⟩
  conv_rhs => rw [← hf.2]
  exact subset_inf_of_forall fun Z hz => (expand Z hz).2

lemma independent_not_forced {A : Family α} (hind : IntInd A)
    {X : Finset α} (hx : X ∈ A) : ¬ForcedAt A X := by
  rintro ⟨hne, heq⟩
  exact hind X hx (above A X) (filter_subset _ _)
    (fun h => (mem_above.mp h).2.ne rfl) hne heq

lemma mem_irr_iff {A : Family α} {X : Finset α} :
    X ∈ irr A ↔ X ∈ A ∧ ¬ForcedAt A X := by
  simp only [irr, mem_filter, ForcedAt, nonempty_iff_ne_empty]
  tauto

theorem recover {C A T : Family α} (hind : IntInd A) (hAT : A ⊆ T)
    (hTA : T ⊆ A ∪ forcedSites C A) : irr T = A := by
  ext X
  rw [mem_irr_iff, forced_fill_iff hAT hTA]
  constructor
  · rintro ⟨ht, hn⟩
    exact (mem_union.mp (hTA ht)).elim id (fun h => (hn (mem_filter.mp h).2).elim)
  · intro ha
    exact ⟨hAT ha, independent_not_forced hind ha⟩

/-- Every site of T outside its irreducibles is strictly forced by those irreducibles. -/
theorem subset_generators_union_forced {C T : Family α} (hTC : T ⊆ C) :
    T ⊆ irr T ∪ forcedSites C (irr T) := by
  intro X hx
  by_cases hi : X ∈ irr T
  · exact mem_union_left _ hi
  · apply mem_union_right
    apply mem_filter.mpr
    refine ⟨hTC hx, ?_⟩
    have hfilter : (irr T).filter (fun Y => X ⊆ Y) = above (irr T) X := by
      ext Y
      simp only [mem_filter, mem_above]
      constructor
      · rintro ⟨hy, hxy⟩
        exact ⟨hy, ssubset_of_subset_of_ne hxy (fun heq => hi (heq ▸ hy))⟩
      · rintro ⟨hy, hxy⟩
        exact ⟨hy, hxy.1⟩
    simpa [ForcedAt, ← hfilter] using inf_irr T X hx

/-- Characterization of a fibre on an arbitrary partial pool, in the original definitions. -/
theorem fibre_iff {C A T : Family α} (hind : IntInd A) (hTC : T ⊆ C) :
    irr T = A ↔ A ⊆ T ∧ T ⊆ A ∪ forcedSites C A := by
  constructor
  · rintro rfl
    exact ⟨irr_subset T, subset_generators_union_forced hTC⟩
  · rintro ⟨hAT, hTA⟩
    exact recover hind hAT hTA

/-- Adding independent optional sites gives exactly 2^f families for f forced pool sites. -/
theorem card_fibre {C A : Family α} (hind : IntInd A) (hAC : A ⊆ C) :
    #(C.powerset.filter (fun T => irr T = A)) = 2 ^ #(forcedSites C A) := by
  classical
  let B := forcedSites C A
  have disj : ∀ X ∈ B, X ∉ A := fun _ hx ha =>
    independent_not_forced hind ha (mem_filter.mp hx).2
  have diff (U : Family α) (hu : U ⊆ B) : (A ∪ U) \ A = U := by
    ext X
    simp only [mem_sdiff, mem_union]
    constructor
    · rintro ⟨ha | h, hn⟩
      · exact (hn ha).elim
      · exact h
    · intro h
      exact ⟨Or.inr h, disj X (hu h)⟩
  have heq : C.powerset.filter (fun T => irr T = A) =
      B.powerset.image (fun U => A ∪ U) := by
    ext T
    simp only [mem_filter, mem_powerset, mem_image]
    constructor
    · rintro ⟨ht, hi⟩
      obtain ⟨hAT, hTA⟩ := (fibre_iff hind ht).mp hi
      refine ⟨T \ A, ?_, ?_⟩
      · intro X hx
        exact (mem_union.mp (hTA (mem_sdiff.mp hx).1)).resolve_left (mem_sdiff.mp hx).2
      · ext X
        simp only [mem_union, mem_sdiff]
        constructor
        · exact fun h => h.elim (fun ha => hAT ha) And.left
        · intro hx
          by_cases ha : X ∈ A
          · exact Or.inl ha
          · exact Or.inr ⟨hx, ha⟩
    · rintro ⟨U, hu, rfl⟩
      have hsub : A ∪ U ⊆ A ∪ B := union_subset_union_right hu
      exact ⟨union_subset hAC (hu.trans (filter_subset _ _)),
        recover hind subset_union_left hsub⟩
  rw [heq, card_image_of_injOn, card_powerset]
  intro U hu V hv h
  simpa only [diff U (mem_powerset.mp hu), diff V (mem_powerset.mp hv)]
    using congrArg (fun W : Family α => W \ A) h

end ForcedFibres

