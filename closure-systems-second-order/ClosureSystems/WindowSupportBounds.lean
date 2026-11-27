import ClosureSystems.LiftWindowCores
import ClosureSystems.FacetSampleCores
import ClosureSystems.WindowHubTransfer

/-! Numerical and geometric inputs of the local theorem for a true window.
Among the positive lower facets of q, only its s unmarked deletions remain. -/
open Finset Real RestrictedWindowOrder WindowHubTransfer WindowHubLeaves FacetSampleCores CoreFlowMoment
open scoped Classical
namespace WindowSupportBounds
variable {α : Type} [Fintype α] [DecidableEq α]
variable (P Q : Finset (Finset α)) (w : P → Q → ℝ)

theorem width (U : Finset α) {r l s : ℕ} (rp : ∀ p∈P, #p=r) (rq : ∀ q∈Q, #q=r+1)
    (uw : #U=l) (size : l+s=r+1) (ρ : ℝ) (pos : 0 < ρ)
    (edge : ∀ p q, 0 < w p q → p.val⊆q.val) (q : row Q U) :
    #(univ.filter (fun p => 0 < scaled P Q U w ρ p q)) ≤ s := by
  let sites := univ.filter (fun p => 0 < scaled P Q U w ρ p q)
  have rank := rq _ (mem_filter.mp q.property).1
  have incl : sites.image Subtype.val ⊆ (q.val \ U).image (fun x => q.val.erase x) := by
    intro b hb; obtain ⟨p,hp,rfl⟩ := mem_image.mp hb
    have sub := edge _ _ ((mul_pos_iff_of_pos_left pos).mp (mem_filter.mp hp).2)
    have pm : p.val∈q.val.powersetCard r := mem_powersetCard.mpr ⟨sub,rp _ (mem_filter.mp p.property).1⟩
    rw [← erase_image q.val rank] at pm
    obtain ⟨x,hx,eq⟩ := mem_image.mp pm
    have missing : x∉U := fun h => notMem_erase x q.val (eq ▸ (mem_filter.mp p.property).2 h)
    exact mem_image.mpr ⟨x,mem_sdiff.mpr ⟨hx,missing⟩,eq⟩
  have c := (card_le_card incl).trans card_image_le
  rw [card_image_of_injective _ Subtype.val_injective,card_sdiff_of_subset (mem_filter.mp q.property).2,rank,uw] at c
  change #sites ≤ s; omega

theorem column {I : Type} [Fintype I] (f : I → ℝ) (s : ℕ) (small : #(univ.filter (fun p => 0 < f p)) ≤ s)
    {C : ℝ} (cp : 0 ≤ C) (nn : ∀ p, 0 ≤ f p) (cap : ∀ p, f p ≤ C) :
    (∑ p, f p) ≤ s*C := by
  let D := univ.filter (fun p => 0 < f p)
  have eq : (∑ p ∈ D, f p)=∑ p, f p := sum_subset (subset_univ _) (fun p _ om =>
    le_antisymm (le_of_not_gt (fun h => om (mem_filter.mpr ⟨mem_univ _,h⟩))) (nn p))
  rw [← eq]
  exact (sum_le_sum (fun p (_ : p∈D) => cap p)).trans (by
    simp only [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast small) cp)

noncomputable def light := univ.filter (fun p : P => 0 < outgoing w p ∧ outgoing w p ≤ 1/2)
noncomputable def saturated := univ.filter (fun p : P => 1/2 < outgoing w p)

theorem cover (T : Finset Q) (hw : ∀ p q, 0 ≤ w p q) (p : P) (hp : p∈hub w T) :
    p∈light P Q w ∨ p∈saturated P Q w := by
  have h := (mem_filter.mp hp).2
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < #(T.filter (fun q => 0 < w p q)) by omega)
  have one : w p q ≤ outgoing w p := single_le_sum (fun t (_ : t∈univ) => hw p t) (mem_univ q)
  have o := (mem_filter.mp hq).2.trans_le one
  by_cases small : outgoing w p ≤ 1/2
  · exact Or.inl (mem_filter.mpr ⟨mem_univ _,o,small⟩)
  · exact Or.inr (mem_filter.mpr ⟨mem_univ _,lt_of_not_ge small⟩)

end WindowSupportBounds
