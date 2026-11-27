import ClosureSystems.CoreGroupEntropy
import ClosureSystems.MixedColumnReserve

/-! A site assigned to one good core contributes one list of disagreements.
Mapping the lists back to the local lower row preserves their cardinalities. -/
open Finset Real CoreGroupEntropy MixedColumnReserve FirstNeighborSample WindowHubLeaves WindowLeafPrices
open scoped Classical
namespace AssignedCoreReserve
variable {P Q Z : Type} [Fintype P] [Fintype Q] [Fintype Z] [DecidableEq P]

theorem assigned (z : P → Q → ℝ) {u : ℝ} (hu : 0 < u) (H : Finset P)
    (hz : ∀ p q, 0 ≤ z p q) (s : ℕ) (width : ∀ q, #(univ.filter (fun p => 0 < z p q)) ≤ s)
    (C : Z → Finset P) (G : (i : Z) → Finset (C i)) (N : (i : Z) → C i → Finset (C i))
    (uniq : Function.Injective (fun a : (i : Z) × G i => a.2.val.val))
    (head : ∀ i, ∀ p ∈ G i, ∀ b ∈ N i p, ∃ q, u ≤ z p.val q ∧ u ≤ z b.val q) :
    u*(∑ i, count (C i) (G i) (N i) H) ≤
      2*s*(∑ q, if (leaves z H q).Nonempty then inHub z H q else 0) := by
  let E := (i : Z) × G i
  let loc := fun a : E => a.2.val.val
  let disagreeAt := fun a : E =>
    disagree (N a.1 a.2.val) (fun b => decide (b.val∈H)) a.2.val
  let targets := fun a : E => (disagreeAt a).image Subtype.val
  let bad := fun p : P => univ.biUnion (fun a : E => if loc a=p then targets a else ∅)
  have eq (a : E) : bad (loc a)=targets a := by
    ext b; simp only [bad,mem_biUnion,mem_univ,true_and]
    constructor
    · rintro ⟨d,hd⟩; by_cases l : loc d=loc a
      · have e : d=a := uniq l; simpa [e] using hd
      · simp [l] at hd
    · intro hb; exact ⟨a,by simpa using hb⟩
  have targetCard (a : E) : #(targets a)=#(disagreeAt a) := card_image_of_injective _ Subtype.val_injective
  have total : (∑ i, count (C i) (G i) (N i) H) ≤ ∑ p, (#(bad p):ℝ) := by
    have inner (i : Z) : count (C i) (G i) (N i) H =
        ∑ v : G i, (#(disagreeAt ⟨i,v⟩):ℝ) :=
      (sum_coe_sort (G i) (fun v => (#(disagree (N i v) (fun b => decide (b.val∈H)) v):ℝ))).symm
    simp_rw [inner]
    rw [← Fintype.sum_sigma (f := fun a : E => (#(disagreeAt a):ℝ))]
    change (∑ a : E, (#(disagreeAt a):ℝ)) ≤ _
    simp_rw [← targetCard,← eq]
    rw [← sum_image (f := fun p => (#(bad p):ℝ)) (g := loc) (fun a _ b _ h => uniq h)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)
  apply (mul_le_mul_of_nonneg_left total hu.le).trans
  apply reserve z u hu H hz s width bad
  intro p b hb
  obtain ⟨a,_,ha⟩ := mem_biUnion.mp hb
  by_cases l : loc a=p
  · rw [if_pos l] at ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
    obtain ⟨vn,diff⟩ := mem_filter.mp hv
    obtain ⟨q,ap,bq⟩ := head a.1 a.2.val a.2.property v vn
    subst p; exact ⟨q,ap,bq,by
      change (a.2.val.val∈H ↔ v.val∉H)
      change decide (v.val∈H) ≠ decide (a.2.val.val∈H) at diff
      by_cases pa : a.2.val.val∈H <;> by_cases pb : v.val∈H <;> simp_all⟩
  · simp [l] at ha

end AssignedCoreReserve
