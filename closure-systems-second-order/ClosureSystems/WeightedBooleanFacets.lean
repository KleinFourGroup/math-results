import ClosureSystems.FacetSampleCores
import ClosureSystems.WindowCoverWeights
import ClosureSystems.WindowFacetWeights

/-! Identify the local weight at an actual upper site with a uniform
sample of its r facet coordinates, including zeros for missing lower sites. -/
open Finset Real WindowCoverWeights WindowFacetWeights FacetSampleCores
open scoped Classical
namespace WeightedBooleanFacets
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (P Q : Finset (Finset α)) (w : P → Q → ℝ)

noncomputable def facet (q : Q) (x : α) := if h : q.val.erase x∈P then w ⟨_,h⟩ q else 0

lemma atom (q : Q) (x : α) : facet P Q w q x=∑ p, if p.val=q.val.erase x then w p q else 0 := by
  unfold facet; split
  next h =>
    let v : P := ⟨q.val.erase x,h⟩
    rw [sum_eq_single v]
    · simp [v]
    · intro b _ bv; have neq : b.val≠q.val.erase x := fun eq => bv (Subtype.ext eq)
      simp [neq]
    · simp
  next h =>
    symm; apply sum_eq_zero; intro b _
    have neq : b.val≠q.val.erase x := fun eq => h (eq ▸ b.property)
    simp [neq]

theorem sum {r : ℕ} (rp : ∀ p∈P, #p=r) (rq : ∀ q∈Q, #q=r+1)
    (edge : ∀ p q, w p q≠0 → p.val⊆q.val) (q : Q) (U : Finset α) (uq : U⊆q.val) :
    (∑ x ∈ q.val \ U, facet P Q w q x)=∑ p, if U⊆p.val then w p q else 0 := by
  simp_rw [atom]; rw [sum_comm]
  apply sum_congr rfl; intro p _
  by_cases zero : w p q=0
  · simp [zero]
  have facetMem : p.val∈q.val.powersetCard r := mem_powersetCard.mpr ⟨edge p q zero,rp _ p.property⟩
  rw [← erase_image q.val (rq _ q.property)] at facetMem
  obtain ⟨y,hy,ey⟩ := mem_image.mp facetMem
  have test (x : α) (hx : x∈q.val) : p.val=q.val.erase x ↔ x=y := by
    constructor
    · intro eq; exact erase_inj q.val hx hy (eq.symm.trans ey.symm)
    · rintro rfl; exact ey.symm
  have allowed : U⊆p.val ↔ y∉U := by
    rw [← ey]; constructor
    · intro sub h; exact notMem_erase _ _ (sub h)
    · intro h x hx; exact mem_erase.mpr ⟨fun eq => h (eq ▸ hx),uq hx⟩
  by_cases inc : y∈U
  · rw [if_neg (by simpa [allowed] using inc)]
    apply sum_eq_zero; intro x hx
    have neq : x≠y := fun eq => (mem_sdiff.mp hx).2 (eq ▸ inc)
    simp [(test x (mem_sdiff.mp hx).1).not.mpr neq]
  · rw [if_pos (allowed.mpr inc),sum_eq_single y]
    · simp [ey]
    · intro x hx neq; simp [(test x (mem_sdiff.mp hx).1).not.mpr neq]
    · intro miss; exact False.elim (miss (mem_sdiff.mpr ⟨hy,inc⟩))

theorem value_eq {r s : ℕ} (rp : ∀ p∈P, #p=r) (rq : ∀ q∈Q, #q=r+1)
    (edge : ∀ p q, w p q≠0 → p.val⊆q.val) (q : Q) (U : Finset α) (uq : U⊆q.val) (b : Q → ℝ) :
    value q.val s (facet P Q w q) (b q) (q.val \ U)=
      localWeight P Q w (fun t => b t-∑ p, w p t) (((r+1:ℕ):ℝ)/s) U q := by
  unfold value localWeight
  have full := sum P Q w rp rq edge q ∅ (empty_subset _)
  simp only [sdiff_empty,empty_subset,ite_true] at full
  rw [full,sum P Q w rp rq edge q U uq,rq _ q.property]

end WeightedBooleanFacets
