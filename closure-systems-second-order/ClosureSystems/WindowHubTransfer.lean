import ClosureSystems.RestrictedWindowOrder
import ClosureSystems.WindowRemainder

/-! All positive neighbors of a lower site occur in every window through it.
The true hub bit survives restriction, and its local income is its scaled
full outflow. This includes columns and rows of weight zero. -/
open Finset RestrictedWindowOrder WindowHubLeaves WindowRemainder
open scoped Classical
namespace WindowHubTransfer
variable {α : Type} [Fintype α] [DecidableEq α]
variable (P Q : Finset (Finset α)) (w : P → Q → ℝ)

noncomputable def restrictSites (P : Finset (Finset α)) (U : Finset α) (T : Finset P) : Finset (row P U) :=
  univ.filter (fun p => incl P U p∈T)

theorem hub_eq (U : Finset α) (T : Finset Q) {ρ : ℝ} (pos : 0 < ρ)
    (edge : ∀ p q, 0 < w p q → p.val⊆q.val) :
    hub (scaled P Q U w ρ) (restrictSites Q U T)=restrictSites P U (hub w T) := by
  ext p
  let M := (restrictSites Q U T).filter (fun q => 0 < scaled P Q U w ρ p q)
  let A := T.filter (fun q => 0 < w (incl P U p) q)
  have matchSet : M.image (incl Q U)=A := by
    ext q; constructor
    · intro h; obtain ⟨b,hb,rfl⟩ := mem_image.mp h
      obtain ⟨bt,bw⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨(mem_filter.mp bt).2,(mul_pos_iff_of_pos_left pos).mp bw⟩
    · intro h; obtain ⟨qt,qw⟩ := mem_filter.mp h
      have uq : U⊆q.val := (mem_filter.mp p.property).2.trans (edge _ _ qw)
      let b : row Q U := ⟨q.val,mem_filter.mpr ⟨q.property,uq⟩⟩
      exact mem_image.mpr ⟨b,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,qt⟩,mul_pos pos qw⟩,rfl⟩
  have eq : #M = #A := (card_image_of_injective M (fun b c e => Subtype.ext (congrArg (fun q : Q => q.val) e))).symm.trans (congrArg card matchSet)
  constructor
  · intro hp; have v : 2 ≤ #M := (mem_filter.mp hp).2
    exact mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,eq ▸ v⟩⟩
  · intro hp; have v : 2 ≤ #A := (mem_filter.mp (mem_filter.mp hp).2).2
    exact mem_filter.mpr ⟨mem_univ _,eq.symm ▸ v⟩

theorem out (U : Finset α) (p : row P U) (ρ : ℝ)
    (edge : ∀ p q, w p q≠0 → p.val⊆q.val) :
    (∑ q, scaled P Q U w ρ p q)=ρ*(∑ q, w (incl P U p) q) := by
  unfold scaled; rw [← mul_sum,sumRow Q U (fun q => w (incl P U p) q)]
  congr 1; apply sum_congr rfl; intro q _
  by_cases h : U⊆q.val
  · simp [h]
  · have wz : w (incl P U p) q=0 := by by_contra ne; exact h ((mem_filter.mp p.property).2.trans (edge _ _ ne))
    simp [wz]

theorem restrictSum (P : Finset (Finset α)) (U : Finset α) (T : Finset P) (f : P → ℝ) :
    (∑ p ∈ restrictSites P U T, f (incl P U p))=∑ p ∈ T, if U⊆p.val then f p else 0 := by
  unfold restrictSites; rw [sum_filter,sumRow P U (fun p => if p∈T then f p else 0)]
  rw [← sum_filter_add_sum_filter_not (s := univ) (fun p => p∈T) (fun p : P => if U⊆p.val then if p∈T then f p else 0 else 0)]
  have eq : univ.filter (fun p => p∈T)=T := by ext; simp
  rw [eq]
  have zero : (∑ p ∈ univ.filter (fun p => p∉T), if U⊆p.val then if p∈T then f p else 0 else 0)=0 := by
    apply sum_eq_zero; intro p hp; simp [(mem_filter.mp hp).2]
  rw [zero,add_zero]; apply sum_congr rfl; intro p hp; simp [hp]

theorem income_eq (U : Finset α) (T : Finset Q) {ρ : ℝ} (pos : 0 < ρ)
    (hw : ∀ p q, 0 ≤ w p q) (edge : ∀ p q, 0 < w p q → p.val⊆q.val) :
    income (scaled P Q U w ρ) (hub (scaled P Q U w ρ) (restrictSites Q U T))=
      ρ*(∑ p ∈ hub w T, if U⊆p.val then ∑ q, w p q else 0) := by
  unfold income; rw [hub_eq P Q w U T pos edge]
  simp_rw [out P Q w U _ ρ (fun p q ne => edge p q (lt_of_le_of_ne (hw p q) ne.symm))]
  rw [← mul_sum,restrictSum P U (hub w T) (fun p => ∑ q, w p q)]

end WindowHubTransfer
