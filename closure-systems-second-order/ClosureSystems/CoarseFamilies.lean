import ClosureSystems.ForcedFibres
/-! The actual objects counted by coarse branch queries. A live
selected site has an allowed outside point common to all its selected
strict supermembers. Removing a positive query leaves an independent
family, and reinserting that query decodes its branch. -/
open Finset ForcedFibres BlockIndependent
open scoped Classical
namespace CoarseFamilies
variable {α : Type*} [Fintype α] [DecidableEq α]
abbrev Names (α : Type*) := Finset α → Finset α
def supports (A : Family α) (p : Finset α) (y : α) := ∀ q∈A,p⊂q → y∈q
noncomputable def good (C : Family α) (W : Names α) : Finset (Family α) := by
  classical
  exact C.powerset.filter (fun A => IntInd A ∧ ∀ p∈A,∃ y∈W p,supports A p y)
lemma mem_good (C : Family α) (W : Names α) (A : Family α) :
    A∈good C W ↔ A⊆C ∧ IntInd A ∧ ∀ p∈A,∃ y∈W p,supports A p y := by
  classical
  simp [good]
lemma witness (A : Family α) (ind : IntInd A) (p : Finset α) (hp : p∈A)
    (small : #p<Fintype.card α) : ∃ y∉p,supports A p y := by
  let S := above A p
  have sub : p ⊆ S.inf id := subset_inf_of_forall (fun q hq => (mem_filter.mp hq).2.le)
  have strict : p ⊂ S.inf id := by
    apply ssubset_of_subset_of_ne sub; intro eq
    by_cases h : S.Nonempty
    · exact independent_not_forced ind hp ⟨h,eq.symm⟩
    · have z := not_nonempty_iff_eq_empty.mp h
      rw [z] at eq; simp only [inf_empty] at eq
      have card : #p=Fintype.card α := by rw [eq]; simp
      omega
  obtain ⟨y,hy,hp'⟩ := exists_of_ssubset strict
  exact ⟨y,hp',fun q hq pq => inf_subset_of_mem (show q∈S from mem_filter.mpr ⟨hq,pq⟩) hy⟩
lemma hereditary {A T : Family α} (sub : T⊆A) (ind : IntInd A) : IntInd T :=
  fun p hp B hB => ind p (sub hp) B (hB.trans sub)
lemma good_sub {A T C C' : Family α} {W : Names α} (h : A∈good C W) (sub : T⊆A)
    (live : T⊆C') : T∈good C' W := by
  obtain ⟨_,ind,ws⟩ := (mem_good ..).mp h
  apply (mem_good ..).mpr; refine ⟨live,hereditary sub ind,?_⟩
  intro p hp; obtain ⟨y,hy,w⟩ := ws p (sub hp)
  exact ⟨y,hy,fun q hq => w q (sub hq)⟩

def exceptions (C : Family α) (p : Finset α) (y : α) :=
  C.filter (fun q => p⊂q ∧ #p+2≤#q ∧ y∉q)
def lowerYes (C : Family α) (p : Finset α) (y : α) :=
  C.erase p \ exceptions C p y

theorem lower_split (C : Family α) (W : Names α) (p : Finset α) :
    #(good C W) ≤ #(good (C.erase p) W)+∑ y∈W p,#(good (lowerYes C p y) W) := by
  classical
  let child := fun y => (good (lowerYes C p y) W).image (insert p)
  have sub : good C W ⊆ good (C.erase p) W ∪ (W p).biUnion child := by
    intro A hA; obtain ⟨live,_,ws⟩ := (mem_good ..).mp hA
    by_cases hit : p∈A
    · obtain ⟨y,hy,w⟩ := ws p hit
      apply mem_union_right; apply mem_biUnion.mpr; refine ⟨y,hy,?_⟩
      apply mem_image.mpr; refine ⟨A.erase p,good_sub hA (erase_subset _ _) ?_,insert_erase hit⟩
      intro q hq
      obtain ⟨ne,mem⟩ := mem_erase.mp hq
      apply mem_sdiff.mpr; refine ⟨mem_erase.mpr ⟨ne,live mem⟩,?_⟩
      intro h; obtain ⟨_,s,_,miss⟩ := mem_filter.mp h; exact miss (w q mem s)
    · apply mem_union_left; exact good_sub hA Subset.rfl (fun q hq =>
        mem_erase.mpr ⟨fun e => hit (e ▸ hq),live hq⟩)
  have bound := (card_le_card sub).trans (card_union_le ..)
  apply bound.trans; apply Nat.add_le_add_left
  exact (card_biUnion_le).trans (sum_le_sum fun _ _ => card_image_le)

def zone (p q : Finset α) := p⊂q ∧ #p+2≤#q ∧ #q≤#p+3
instance (p q : Finset α) : Decidable (zone p q) := by unfold zone; infer_instance
def restrict (W : Names α) (q p : Finset α) := if zone p q then W p ∩ (q \ p) else W p
def upperYes (C : Family α) (W : Names α) (q : Finset α) :=
  (C.erase q).filter (fun p => (restrict W q p).Nonempty)
def risky (C : Family α) (W : Names α) (q : Finset α) :=
  C.filter (fun p => zone p q ∧ ¬W p ⊆ q)

theorem upper_split (C : Family α) (W : Names α) (q : Finset α)
    (out : ∀ p∈C,∀ y∈W p,y∉p) :
    #(good C W) ≤ #(good (C.erase q) W)+#(good (upperYes C W q) (restrict W q)) := by
  classical
  have sub : good C W ⊆ good (C.erase q) W ∪ (good (upperYes C W q) (restrict W q)).image (insert q) := by
    intro A hA; obtain ⟨live,ind,ws⟩ := (mem_good ..).mp hA
    by_cases hit : q∈A
    · apply mem_union_right; apply mem_image.mpr
      refine ⟨A.erase q,?_,insert_erase hit⟩
      have keep (p : Finset α) (hp : p∈A) : ∃ y∈restrict W q p,supports A p y := by
        obtain ⟨y,hy,w⟩ := ws p hp
        refine ⟨y,?_,w⟩; unfold restrict; split
        · rename_i zone; exact mem_inter.mpr ⟨hy,mem_sdiff.mpr ⟨w q hit zone.1,out p (live hp) y hy⟩⟩
        · exact hy
      apply (mem_good ..).mpr
      refine ⟨?_,hereditary (erase_subset _ _) ind,?_⟩
      · intro p hp; obtain ⟨ne,mem⟩ := mem_erase.mp hp; obtain ⟨y,hy,_⟩ := keep p mem
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨ne,live mem⟩,y,hy⟩
      · intro p hp; obtain ⟨y,hy,w⟩ := keep p (mem_of_mem_erase hp)
        exact ⟨y,hy,fun v hv => w v (mem_of_mem_erase hv)⟩
    · apply mem_union_left; exact good_sub hA Subset.rfl (fun p hp =>
        mem_erase.mpr ⟨fun e => hit (e ▸ hp),live hp⟩)
  exact ((card_le_card sub).trans (card_union_le ..)).trans (Nat.add_le_add_left card_image_le _)

end CoarseFamilies
