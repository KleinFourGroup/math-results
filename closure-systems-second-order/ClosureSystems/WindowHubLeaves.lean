import ClosureSystems.WindowMatchingBudget
import ClosureSystems.ConditionalRowCharge

/-! The hub mask is computed from the selected upper sites of a window.
All their positive nonhub facets are disjoint, irrespective of edge weights. -/
open Finset Real LeafMatchingCount
open scoped Classical
namespace WindowHubLeaves
variable {P Q A : Type*} [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]
variable (w : P → Q → ℝ)

noncomputable def hub (sel : Finset Q) : Finset P :=
  univ.filter (fun p => 2 ≤ #(sel.filter (fun q => 0 < w p q)))
noncomputable def leaves (H : Finset P) (q : Q) : Finset P :=
  univ.filter (fun p => p ∉ H ∧ 0 < w p q)
noncomputable def large (H : Finset P) (d : ℕ) : Finset Q :=
  univ.filter (fun q => d ≤ #(leaves w H q))

theorem disjoint (sel : Finset Q) :
    (sel : Set Q).Pairwise (fun q t => Disjoint (leaves w (hub w sel) q) (leaves w (hub w sel) t)) := by
  intro q hq t ht qt
  rw [Finset.disjoint_left]; intro p pq pt
  obtain ⟨ph,pw⟩ := (mem_filter.mp pq).2
  have sub : {q,t} ⊆ sel.filter (fun a => 0 < w p a) :=
    insert_subset (mem_filter.mpr ⟨hq,pw⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨ht,(mem_filter.mp pt).2.2⟩))
  apply ph
  exact mem_filter.mpr ⟨mem_univ _,by simpa [qt] using card_le_card sub⟩

theorem total_leaves (sel : Finset Q) :
    (∑ q ∈ sel, #(leaves w (hub w sel) q)) ≤ Fintype.card P := by
  rw [← card_biUnion (disjoint w sel)]
  exact card_le_univ _

theorem matching (sel : Finset Q) (d : ℕ) :
    sel ∩ large w (hub w sel) d ∈ matchings (leaves w (hub w sel)) (large w (hub w sel) d) := by
  exact mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,(disjoint w sel).mono (by exact inter_subset_left)⟩

end WindowHubLeaves
