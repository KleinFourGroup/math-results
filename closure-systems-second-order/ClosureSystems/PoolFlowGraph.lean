import ClosureSystems.MaxPoolScore
import ClosureSystems.FlowComparison

/-! Concrete vertices are the sites of the surviving pool. An ordered pair
has positive capacity only when it is a genuine one-, two- or three-step
label violation. Marking (u,y) deletes precisely its length-two and
length-three edges containing y in the added set. -/
open Finset ChangingWitnesses CleanupRequirements PoolEdgePrices SharpPoolDensity ThresholdRounding
open scoped Classical
namespace PoolFlowGraph
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (C : Family α)
abbrev Vertex := ↥C
abbrev Edge := Vertex C × Vertex C
abbrev Star := Vertex C × α

def diff (e : Edge C) := e.2.val \ e.1.val
def active (name : Finset α → α) (e : Edge C) :=
  e.1.val ⊂ e.2.val ∧ name e.1.val ∉ e.2.val ∧ #(diff C e)≤3
noncomputable def capacity (name : Finset α → α) (L : ℕ) (e : Edge C) : ℝ :=
  if active C name e then (1000000000000*Real.exp 8)*unitFee (Fintype.card α) L #(diff C e) else 0
noncomputable def stars (e : Edge C) : Finset (Star C) :=
  if 2≤#(diff C e) ∧ #(diff C e)≤3 then (diff C e).image (fun y => (e.1,y)) else ∅
noncomputable def mark (Z : Finset (Star C)) (u : Finset α) : Finset α :=
  (Z.filter (fun s => s.1.val=u)).image Prod.snd
def sites (R : Finset (Vertex C)) : Family α := R.image Subtype.val

omit [Fintype α] in
lemma width (e : Edge C) : #(stars C e)≤3 := by
  unfold stars; split
  · rename_i h; exact card_image_le.trans h.2
  · simp

omit [Fintype α] in
lemma owner (e : Edge C) (s : Star C) (h : s ∈ stars C e) : s.1=e.1 := by
  unfold stars at h; split at h
  · obtain ⟨_,_,rfl⟩ := mem_image.mp h; rfl
  · simp at h

omit [Fintype α] in
lemma site_mem (R : Finset (Vertex C)) (u : Vertex C) : u.val ∈ sites C R ↔ u∈R := by
  simp [sites]

omit [Fintype α] in
lemma mark_mem (Z : Finset (Star C)) (u : Vertex C) (y : α) :
    y ∈ mark C Z u.val ↔ (u,y)∈Z := by
  simp only [mark,mem_image,mem_filter]
  constructor
  · rintro ⟨⟨p,z⟩,⟨mem,eq⟩,rfl⟩
    exact (Subtype.ext eq : p=u) ▸ mem
  · intro h; exact ⟨(u,y),⟨h,rfl⟩,rfl⟩

omit [Fintype α] in
lemma star_free (Z : Finset (Star C)) (e : Edge C) :
    Disjoint (stars C e) Z ↔ ¬(2≤#(diff C e) ∧ #(diff C e)≤3 ∧
      ((diff C e)∩mark C Z e.1.val).Nonempty) := by
  by_cases h : 2≤#(diff C e) ∧ #(diff C e)≤3
  · rw [stars,ite_eq_left h,Finset.disjoint_left]
    constructor
    · intro no yes
      obtain ⟨y,mem⟩ := yes.2.2
      obtain ⟨din,marked⟩ := mem_inter.mp mem
      exact no (mem_image.mpr ⟨y,din,rfl⟩) ((mark_mem C Z e.1 y).mp marked)
    · intro no s smem z
      obtain ⟨y,din,rfl⟩ := mem_image.mp smem
      exact no ⟨h.1,h.2,⟨y,mem_inter.mpr ⟨din,(mark_mem C Z e.1 y).mpr z⟩⟩⟩
  · simp [stars,h]; tauto

lemma edge_eq (R : Finset (Vertex C)) (Z : Finset (Star C)) (name : Finset α → α) (L : ℕ) :
    (∑ e ∈ surviving Prod.fst Prod.snd (stars C) R Z, capacity C name L e) =
      (1000000000000*Real.exp 8) * ∑ u ∈ sites C R,
        ∑ q ∈ (plain (sites C R) name (mark C Z u) u).filter (fun q => #(q\u)≤3),
          unitFee (Fintype.card α) L #(q\u) := by
  let E := fun u => (plain (sites C R) name (mark C Z u) u).filter (fun q => #(q\u)≤3)
  let B : ℝ := 1000000000000*Real.exp 8
  have er (u : Vertex C) : E u.val =
      (R.filter (fun q => active C name (u,q) ∧ Disjoint (stars C (u,q)) Z)).image Subtype.val := by
    ext q
    simp only [E,plain,violates,mem_filter,sites,mem_image]
    constructor
    · rintro ⟨⟨⟨⟨v,vr,rfl⟩,sub,missing⟩,no⟩,size⟩
      exact ⟨v,⟨vr,⟨sub,missing,size⟩,(star_free C Z (u,v)).mpr no⟩,rfl⟩
    · rintro ⟨v,⟨vr,⟨sub,missing,size⟩,free⟩,rfl⟩
      exact ⟨⟨⟨⟨v,vr,rfl⟩,sub,missing⟩,(star_free C Z (u,v)).mp free⟩,size⟩
  change _ = B*∑ u ∈ sites C R, ∑ q ∈ E u, _
  unfold sites
  rw [sum_image (fun _ _ _ _ eq => Subtype.ext eq),mul_sum]
  simp only [er,sum_image (fun _ _ _ _ eq => Subtype.ext eq),mul_sum]
  unfold surviving
  rw [sum_filter,Fintype.sum_prod_type]
  have write (f : Vertex C → ℝ) : (∑ u ∈ R, f u) = ∑ u : Vertex C, if u∈R then f u else 0 := by
    rw [← sum_filter]; congr 1; ext u; simp
  rw [write]
  apply sum_congr rfl
  intro u _
  by_cases hu : u∈R
  · simp only [hu,ite_true,true_and]
    rw [sum_filter,write]
    apply sum_congr rfl
    intro q _
    by_cases hq : q∈R <;> by_cases op : active C name (u,q) <;>
      by_cases fr : Disjoint (stars C (u,q)) Z <;> simp [hq,op,fr,capacity,diff,B] at *
  · simp [hu]


end PoolFlowGraph
