import ClosureSystems.CorePartnerMass

/-! On actual Boolean rows, distinct lower facets at a common head
determine their head by union and their unique codimension-two core by
intersection. All partners at a core number at most the ground size. -/
open Finset CorePartnerMass
open scoped Classical
namespace FacetPartnerCores
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (P Q : Finset (Finset α)) (w : P → Q → ℝ) (u : ℝ)

noncomputable def allAt (p : P) : Finset P := univ.biUnion (partners w u p)
noncomputable def atCore (p : P) (Z : Finset α) : Finset P :=
  (allAt P Q w u p).filter (fun p' => p.val ∩ p'.val=Z)

omit [Fintype α] in
lemma fields {a : ℕ} {p b q : Finset α} (hp : #p=a+1) (hb : #b=a+1) (hq : #q=a+2)
    (pb : p≠b) (pq : p⊆q) (bq : b⊆q) : p∪b=q ∧ #(p∩b)=a := by
  have sub : p⊆p∪b := subset_union_left
  have strict : p⊂p∪b := Finset.ssubset_iff_subset_ne.mpr ⟨sub,by
    intro eq
    have bp : b⊆p := eq ▸ subset_union_right
    exact pb (eq_of_subset_of_card_le bp (by omega)).symm⟩
  have big := card_lt_card strict
  have eq := eq_of_subset_of_card_le (union_subset pq bq) (by omega)
  have card := card_union_add_card_inter p b
  exact ⟨eq,by rw [eq] at card; omega⟩

theorem count {a : ℕ} (hu : 0 < u) (rp : ∀ p ∈ P, #p=a+1) (rq : ∀ q ∈ Q, #q=a+2)
    (edge : ∀ p q, 0 < w p q → p.val⊆q.val) (p : P) :
    (∑ q, #(partners w u p q)) = ∑ Z ∈ p.val.powersetCard a, #(atCore P Q w u p Z) := by
  have info (b : P) (q : Q) (h : b∈partners w u p q) : p.val∪b.val=q.val ∧ #(p.val∩b.val)=a := by
    obtain ⟨bp,hp,hb⟩ := (mem_filter.mp h).2
    exact fields (rp _ p.property) (rp _ b.property) (rq _ q.property)
      (fun e => bp (Subtype.ext e.symm)) (edge _ _ (hu.trans_le hp)) (edge _ _ (hu.trans_le hb))
  have dj : ∀ q ∈ (univ : Finset Q), ∀ r ∈ (univ : Finset Q), q≠r → Disjoint (partners w u p q) (partners w u p r) := by
    intro q _ r _ neq; rw [Finset.disjoint_left]; intro b bq br
    exact neq (Subtype.ext ((info b q bq).1.symm.trans (info b r br).1))
  have join : #(allAt P Q w u p)=∑ q, #(partners w u p q) := card_biUnion dj
  rw [← join]
  apply card_eq_sum_card_fiberwise (f := fun b : P => p.val∩b.val)
  intro b hb
  obtain ⟨q,_,bq⟩ := mem_biUnion.mp hb
  exact mem_powersetCard.mpr ⟨inter_subset_left,(info b q bq).2⟩

theorem degree {a : ℕ} (rp : ∀ p ∈ P, #p=a+1) (p : P) {Z : Finset α} (hz : #Z=a) :
    #(atCore P Q w u p Z) ≤ Fintype.card α := by
  let N := atCore P Q w u p Z
  have sub : N.image Subtype.val ⊆ (univ : Finset α).image (fun y => insert y Z) := by
    intro b hb
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
    have eq := (mem_filter.mp hv).2
    have incl : Z⊆v.val := eq ▸ inter_subset_right
    have card := rp _ v.property
    have strict : Z⊂v.val := Finset.ssubset_iff_subset_ne.mpr ⟨incl,fun e => by rw [← e] at card; omega⟩
    obtain ⟨y,ym,hsub⟩ := ssubset_iff_exists_cons_subset.mp strict
    exact mem_image.mpr ⟨y,mem_univ _,eq_of_subset_of_card_le (by simpa using hsub)
      (by rw [card_insert_of_notMem ym]; omega)⟩
  calc #N = #(N.image Subtype.val) := (card_image_of_injective _ Subtype.val_injective).symm
       _ ≤ _ := (card_le_card sub).trans (card_image_le.trans (card_univ (α := α)).le)

end FacetPartnerCores
