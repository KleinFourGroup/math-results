import ClosureSystems.PaperVarianceBand
import ClosureSystems.BadPivotBits

/-! A deleted same-label source in the pivot produces a concrete violating
incidence. A retained incidence needs its added points and the source's
own label at the live endpoint; a discarded star needs just its centre
and that label. Truncate a longer difference to four points. -/
open Finset ChainModel ChangingWitnesses StoppedDyadCharge AcquiredPointLift
open scoped Classical
namespace CleanupRequirements
variable {α : Type*} [Fintype α] [DecidableEq α]

def violates (C : Family α) (name : Finset α → α) (u : Finset α) :=
  C.filter (fun q => u ⊂ q ∧ name u ∉ q)

def plain (C : Family α) (name : Finset α → α) (marks u : Finset α) :=
  (violates C name u).filter (fun q => ¬(2 ≤ #(q\u) ∧ #(q\u) ≤ 3 ∧ ((q\u) ∩ marks).Nonempty))

noncomputable def picked (u q : Finset α) : Finset α :=
  (exists_subset_card_eq (min_le_right 4 #(q\u))).choose

omit [Fintype α] in
lemma picked_spec (u q : Finset α) : picked u q ⊆ q\u ∧ #(picked u q)=min 4 #(q\u) :=
  (exists_subset_card_eq (min_le_right 4 #(q\u))).choose_spec

noncomputable def edgeSet (name : Finset α → α) (u q : Finset α) :=
  insert (name u) (u ∪ picked u q)

def starSet (name : Finset α → α) (u : Finset α) (y : α) := insert (name u) (insert y u)

def centers (name : Finset α → α) (marks u : Finset α) := marks.filter (fun y => y ∉ u ∧ y ≠ name u)

lemma edge_size (C : Family α) (name : Finset α → α) {u q : Finset α} (hq : q ∈ violates C name u) :
    #(edgeSet name u q)=#u+(2+(min 4 #(q\u)-1)) := by
  obtain ⟨_,sub,missing⟩ := mem_filter.mp hq
  have p := picked_spec u q
  have dj : Disjoint u (picked u q) := by
    apply disjoint_left.mpr
    exact fun y hu hy => (mem_sdiff.mp (p.1 hy)).2 hu
  have no : name u ∉ u ∪ picked u q := by
    intro h
    rcases mem_union.mp h with hu|hp
    · exact missing (sub.le hu)
    · exact missing (mem_sdiff.mp (p.1 hp)).1
  have c := card_lt_card sub
  have diff := card_sdiff_of_subset sub.le
  rw [edgeSet,card_insert_of_notMem no,card_union_of_disjoint dj,p.2]
  omega

omit [Fintype α] in
lemma star_size (name : Finset α → α) (marks u : Finset α) {y : α}
    (hx : name u ∉ u) (hy : y ∈ centers name marks u) : #(starSet name u y)=#u+(2+0) := by
  obtain ⟨_,out,ne⟩ := mem_filter.mp hy
  simp [starSet,hx,out,Ne.symm ne]

lemma cover (C : Family α) (name : Finset α → α) (marks u q w : Finset α)
    (hq : q ∈ violates C name u) (hqw : q ⊆ w) (hx : name u ∈ w) :
    (∃ y ∈ centers name marks u, starSet name u y ⊆ w) ∨
      (q ∈ plain C name marks u ∧ edgeSet name u q ⊆ w) := by
  obtain ⟨_,sub,missing⟩ := mem_filter.mp hq
  by_cases h : 2 ≤ #(q\u) ∧ #(q\u) ≤ 3 ∧ ((q\u) ∩ marks).Nonempty
  · obtain ⟨y,hy⟩ := h.2.2
    obtain ⟨hm,hy'⟩ := mem_inter.mp hy
    obtain ⟨hyq,hyu⟩ := mem_sdiff.mp hm
    refine Or.inl ⟨y,mem_filter.mpr ⟨hy',hyu,fun he => missing (he ▸ hyq)⟩,
      insert_subset hx (insert_subset (hqw hyq) (sub.le.trans hqw))⟩
  · exact Or.inr ⟨mem_filter.mpr ⟨hq,h⟩,insert_subset hx (union_subset (sub.le.trans hqw)
      (fun y hy => hqw (mem_sdiff.mp ((picked_spec u q).1 hy)).1))⟩

/-- The actual nonmaximal class used in the cutoff bound. The higher source
has the same label, so that label is different from every added point. -/
lemma dirty (C : Family α) (lab : Finset α → Option α) (name : Finset α → α)
    (hn : ∀ u ∈ C, lab u=some (name u) ∧ name u ∉ u) {x : α} {u v : Finset α}
    (hu : u ∈ PivotPool.F C lab x \ PivotCut.clean (PivotPool.F C lab x) v) (sub : u ⊆ v) :
    u ∈ C ∧ name u=x ∧ ∃ q ∈ violates C name u, q ⊆ v := by
  obtain ⟨src,nonmax⟩ := mem_sdiff.mp hu
  obtain ⟨hc,he⟩ := mem_filter.mp src
  have nx : name u=x := Option.some.inj ((hn u hc).1.symm.trans he)
  have ex : ∃ q ∈ PivotPool.F C lab x, u ⊂ q ∧ q ⊆ v := by
    by_contra! no
    exact nonmax (mem_filter.mpr ⟨mem_filter.mpr ⟨src,sub⟩,no⟩)
  obtain ⟨q,hq,huq,hqv⟩ := ex
  obtain ⟨qc,qe⟩ := mem_filter.mp hq
  have nq : name q=x := Option.some.inj ((hn q qc).1.symm.trans qe)
  exact ⟨hc,nx,q,mem_filter.mpr ⟨qc,huq,by rw [nx,← nq]; exact (hn q qc).2⟩,hqv⟩

end CleanupRequirements
