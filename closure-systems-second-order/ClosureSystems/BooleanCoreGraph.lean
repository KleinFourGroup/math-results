import ClosureSystems.FacetPartnerCores

/-! The local good-core graph on its own carrier. Lifting its neighbors
to the global row preserves every edge and the exact degree. -/
open Finset FacetPartnerCores CorePartnerMass
open scoped Classical
namespace BooleanCoreGraph
variable {α : Type} [DecidableEq α] [Fintype α]
variable (P Q : Finset (Finset α)) (w : P → Q → ℝ)

def carrier (Z : Finset α) : Finset P := univ.filter (fun p => Z⊆p.val)
noncomputable def adjacent (u : ℝ) (Z : Finset α) (p : carrier P Z) : Finset (carrier P Z) :=
  univ.filter (fun b => b.val∈atCore P Q w u p.val Z)

theorem size (Z : Finset α) {a : ℕ} (sz : #Z=a) (rp : ∀ p∈P, #p=a+1) :
    #(carrier P Z) ≤ Fintype.card α := by
  have sub : (carrier P Z).image Subtype.val ⊆ (univ : Finset α).image (fun y => insert y Z) := by
    intro p hp; obtain ⟨v,hv,rfl⟩ := mem_image.mp hp
    have inc : Z⊆v.val := (mem_filter.mp hv).2
    have strict : Z⊂v.val := Finset.ssubset_iff_subset_ne.mpr ⟨inc,fun eq => by
      have big := rp v.val v.property; rw [← eq,sz] at big; omega⟩
    obtain ⟨y,hy,below⟩ := ssubset_iff_exists_cons_subset.mp strict
    exact mem_image.mpr ⟨y,mem_univ _,eq_of_subset_of_card_le (by simpa using below)
      (by rw [card_insert_of_notMem hy,sz,rp _ v.property])⟩
  have count := (card_le_card sub).trans (card_image_le.trans (card_univ (α := α)).le)
  rwa [card_image_of_injective _ Subtype.val_injective] at count

theorem degree (u : ℝ) (Z : Finset α) (p : carrier P Z) :
    #(adjacent P Q w u Z p)=#(atCore P Q w u p.val Z) := by
  rw [← card_image_of_injective _ Subtype.val_injective]
  congr 1; ext b; constructor
  · intro h; obtain ⟨v,hv,rfl⟩ := mem_image.mp h; exact (mem_filter.mp hv).2
  · intro h
    have sub : Z⊆b.val := (mem_filter.mp h).2 ▸ inter_subset_right
    let v : carrier P Z := ⟨b,mem_filter.mpr ⟨mem_univ _,sub⟩⟩
    exact mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

theorem head (u : ℝ) (Z : Finset α) (p b : carrier P Z) (h : b∈adjacent P Q w u Z p) :
    ∃ q, u ≤ w p.val q ∧ u ≤ w b.val q := by
  have atc := (mem_filter.mp h).2
  obtain ⟨q,_,both⟩ := mem_biUnion.mp (mem_filter.mp atc).1
  exact ⟨q,(mem_filter.mp both).2.2⟩

end BooleanCoreGraph
