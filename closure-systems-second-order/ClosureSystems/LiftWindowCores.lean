import ClosureSystems.RestrictedWindowOrder
import ClosureSystems.BooleanCoreGraph
import ClosureSystems.GoodCoreBudget

/-! A good global core above the window center stays good at the actual
restricted and rescaled incidences. Every witness head and both facets
remain in this window. -/
open Finset Real RestrictedWindowOrder CorePartnerMass FacetPartnerCores
open scoped Classical
namespace LiftWindowCores
variable {α : Type} [Fintype α] [DecidableEq α]
variable (P Q : Finset (Finset α)) (w : P → Q → ℝ)

theorem survive (U Z : Finset α) (sub : U⊆Z) (p : row P U)
    {ρ u : ℝ} (pos : 0 ≤ ρ) (hu : 0 < u) (edge : ∀ p q, 0 < w p q → p.val⊆q.val) :
    #(atCore P Q w u (incl P U p) Z) ≤
      #(atCore (row P U) (row Q U) (scaled P Q U w ρ) (ρ*u) p Z) := by
  let small := atCore (row P U) (row Q U) (scaled P Q U w ρ) (ρ*u) p Z
  have contains : atCore P Q w u (incl P U p) Z ⊆ small.image (incl P U) := by
    intro b hb
    obtain ⟨join,core⟩ := mem_filter.mp hb
    obtain ⟨q,_,hq⟩ := mem_biUnion.mp join
    obtain ⟨neq,first,second⟩ := (mem_filter.mp hq).2
    have zb : Z⊆b.val := core ▸ inter_subset_right
    have uq : U⊆q.val := (mem_filter.mp p.property).2.trans (edge _ _ (hu.trans_le first))
    let bl : row P U := ⟨b.val,mem_filter.mpr ⟨b.property,sub.trans zb⟩⟩
    let ql : row Q U := ⟨q.val,mem_filter.mpr ⟨q.property,uq⟩⟩
    have ne : bl≠p := fun eq => neq (congrArg (incl P U) eq)
    refine mem_image.mpr ⟨bl,mem_filter.mpr ⟨mem_biUnion.mpr ⟨ql,mem_univ _,?_⟩,core⟩,rfl⟩
    exact mem_filter.mpr ⟨mem_univ _,ne,mul_le_mul_of_nonneg_left first pos,mul_le_mul_of_nonneg_left second pos⟩
  exact (card_le_card contains).trans card_image_le

def cores (a : ℕ) (U : Finset α) :=
  ((univ : Finset α).powersetCard a).filter (fun Z => U⊆Z)

theorem localEligible (U Z : Finset α) (p : row P U) {ρ u : ℝ} {a g : ℕ}
    (pos : 0 ≤ ρ) (hu : 0 < u) (edge : ∀ p q, 0 < w p q → p.val⊆q.val)
    (sub : U⊆Z) (good : Z∈GoodCoreBudget.good P Q w u a g (incl P U p)) :
    ∃ i : cores a U, ∃ hp : p∈BooleanCoreGraph.carrier (row P U) i.val,
      g ≤ #(BooleanCoreGraph.adjacent (row P U) (row Q U) (scaled P Q U w ρ) (ρ*u) i.val ⟨p,hp⟩) := by
  obtain ⟨core,deg⟩ := mem_filter.mp good
  obtain ⟨zp,sz⟩ := mem_powersetCard.mp core
  let i : cores a U := ⟨Z,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,sz⟩,sub⟩⟩
  have hp : p∈BooleanCoreGraph.carrier (row P U) i.val := mem_filter.mpr ⟨mem_univ _,zp⟩
  refine ⟨i,hp,?_⟩
  rw [BooleanCoreGraph.degree]
  exact deg.trans (survive P Q w U Z sub p pos hu edge)

end LiftWindowCores
