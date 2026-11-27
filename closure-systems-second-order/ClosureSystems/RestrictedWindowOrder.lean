import ClosureSystems.WindowCoverWeights
import ClosureSystems.WindowLeafPrices

/-! Restrict a given complete row order to the upper sites above an actual
window, preserving its order, its selections, and its scaled facet weights. -/
open Finset FarStarEntropy WindowCoverWeights WindowHubLeaves WindowLeafPrices
open scoped Classical
namespace RestrictedWindowOrder
variable {α A : Type*} [DecidableEq α] [Fintype A]

def row (Q : Finset (Finset α)) (U : Finset α) := Q.filter (fun q => U⊆q)
def incl (Q : Finset (Finset α)) (U : Finset α) (q : row Q U) : Q :=
  ⟨q.val,(mem_filter.mp q.property).1⟩
def orderedRow (Q : Finset (Finset α)) (U : Finset α) : List Q → List (row Q U)
  | [] => []
  | q::qs => if h : U⊆q.val then ⟨q.val,mem_filter.mpr ⟨q.property,h⟩⟩ ::orderedRow Q U qs else orderedRow Q U qs

lemma back (Q : Finset (Finset α)) (U : Finset α) (is : List Q) :
    (orderedRow Q U is).map (incl Q U)=is.filter (fun q => decide (U⊆q.val)) := by
  induction is with
  | nil => simp [orderedRow]
  | cons q is ih => by_cases h : U⊆q.val <;> simp [orderedRow,h,incl,ih]

lemma nodup (Q : Finset (Finset α)) (U : Finset α) (is : List Q) (nd : is.Nodup) :
    (orderedRow Q U is).Nodup := by
  have mapped : ((orderedRow Q U is).map (incl Q U)).Nodup := by rw [back]; exact nd.filter _
  exact mapped.of_map _

lemma allSites (Q : Finset (Finset α)) (U : Finset α) (is : List Q) (allq : is.toFinset=univ) :
    (orderedRow Q U is).toFinset=univ := by
  apply eq_univ_of_forall; intro q
  have h : incl Q U q ∈ is := List.mem_toFinset.mp (allq ▸ mem_univ _)
  have hit : incl Q U q∈(orderedRow Q U is).map (incl Q U) := by
    rw [back]; exact List.mem_filter.mpr ⟨h,by simp [incl,(mem_filter.mp q.property).2]⟩
  obtain ⟨v,hv,eq⟩ := List.mem_map.mp hit
  have e : v=q := Subtype.ext (congrArg (fun a : Q => a.val) eq)
  exact List.mem_toFinset.mpr (e ▸ hv)

lemma mapOrder {I J : Type*} (f : I → J) (x : J → A → Bool) (v : J → ℝ) (is : List I) (m : A → ℝ) :
    ordered x v (is.map f) m=ordered (fun i => x (f i)) (fun i => v (f i)) is m := by
  induction is generalizing m with
  | nil => simp [ordered]
  | cons i is ih => simp [ordered,ih]

lemma sumRow (P : Finset (Finset α)) (U : Finset α) (f : P → ℝ) :
    (∑ p : row P U, f (incl P U p))=∑ p, if U⊆p.val then f p else 0 := by
  rw [← sum_filter]
  let T := (univ : Finset P).filter (fun p => U⊆p.val)
  have eq : (univ : Finset (row P U)).image (incl P U)=T := by
    ext p; constructor
    · intro mem; obtain ⟨b,_,rfl⟩ := mem_image.mp mem
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp b.property).2⟩
    · intro mem
      exact mem_image.mpr ⟨⟨p.val,mem_filter.mpr ⟨p.property,(mem_filter.mp mem).2⟩⟩,mem_univ _,rfl⟩
  change _=∑ p ∈ T, f p
  rw [← eq,sum_image]
  intro b _ c _ e; exact Subtype.ext (congrArg (fun a : P => a.val) e)

noncomputable def scaled (P Q : Finset (Finset α)) (U : Finset α) (w : P → Q → ℝ) (ρ : ℝ)
    (p : row P U) (q : row Q U) := ρ*w (incl P U p) (incl Q U q)

theorem weight_eq (P Q : Finset (Finset α)) (U : Finset α) (w : P → Q → ℝ) (slack : Q → ℝ)
    (ρ : ℝ) (q : row Q U) :
    weight (scaled P Q U w ρ) (fun b => slack (incl Q U b)) q=
      localWeight P Q w slack ρ U (incl Q U q) := by
  unfold weight scaled localWeight; rw [← mul_sum,sumRow P U (fun p => w p (incl Q U q))]

end RestrictedWindowOrder
