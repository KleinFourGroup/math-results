import Mathlib

/-! Every large pool of candidate edges of a linear hypergraph contains
an edge conflicting with enough others. Edges can have different sizes.
A conflict is a shared leaf between two different edges. -/
open Finset
open scoped Classical
namespace LinearLeafPivot
variable {E V : Type*} [DecidableEq E] [DecidableEq V] [Fintype V]
variable (L : E → Finset V)

def hit (e : E) (v : V) : ℕ := if v ∈ L e then 1 else 0
def deg (S : Finset E) (v : V) := ∑ e ∈ S, hit L e v
def neighbors (S : Finset E) (e : E) := S.filter (fun f => e≠f ∧ ¬Disjoint (L e) (L f))

omit [DecidableEq E] in
lemma hits (e : E) : ∑ v, hit L e v = #(L e) := by
  simp [hit]

omit [DecidableEq E] in
lemma both (e f : E) : ∑ v, hit L e v * hit L f v = #(L e ∩ L f) := by
  have eq (v : V) : hit L e v*hit L f v = if v ∈ L e ∩ L f then 1 else 0 := by
    by_cases h : v ∈ L e <;> simp [hit,h]
  simp_rw [eq]
  rw [sum_boole,filter_mem_eq_inter,univ_inter,Nat.cast_id]

omit [DecidableEq E] in
lemma total (S : Finset E) : ∑ v, deg L S v = ∑ e ∈ S, #(L e) := by
  unfold deg
  rw [sum_comm]; simp_rw [hits]

omit [DecidableEq E] in
lemma pairs (S : Finset E) : (∑ v, (deg L S v)^2) = ∑ e ∈ S, ∑ f ∈ S, #(L e ∩ L f) := by
  simp only [deg,sq,sum_mul,mul_sum]
  rw [sum_comm]; apply sum_congr rfl; intro e _
  rw [sum_comm]; simp_rw [both]
  apply sum_congr rfl; intro f _; rw [inter_comm]

lemma pairs_le (S : Finset E) (lin : ∀ e ∈ S, ∀ f ∈ S, e ≠ f → #(L e ∩ L f)≤1) :
    (∑ v, (deg L S v)^2) ≤ (∑ e ∈ S, #(L e)) + ∑ e ∈ S, #(neighbors L S e) := by
  rw [pairs,← sum_add_distrib]
  apply sum_le_sum
  intro e he
  have per (f : E) (hf : f∈S) : #(L e ∩ L f) ≤
      (if e=f then #(L e) else 0) + (if e≠f ∧ ¬Disjoint (L e) (L f) then 1 else 0) := by
    by_cases ef : e=f
    · subst f; simp
    by_cases dj : Disjoint (L e) (L f)
    · simp [ef,dj,disjoint_iff_inter_eq_empty.mp dj]
    · simpa [ef,dj] using lin e he f hf ef
  apply (sum_le_sum per).trans_eq
  rw [sum_add_distrib,sum_boole]
  simp [neighbors,he]

theorem exists_pivot (S : Finset E) (hS : S.Nonempty) {a : ℕ}
    (sizes : ∀ e ∈ S, a≤#(L e))
    (lin : ∀ e ∈ S, ∀ f ∈ S, e≠f → #(L e ∩ L f)≤1)
    (large : 2*Fintype.card V ≤ a*#S) :
    ∃ e ∈ S, a^2*#S ≤ 2*Fintype.card V*#(neighbors L S e) := by
  let T := ∑ e ∈ S, #(L e)
  let Vn := Fintype.card V
  let Z := ∑ e ∈ S, #(neighbors L S e)
  have st : a*#S≤T := by simpa [T,mul_comm] using (sum_le_sum sizes)
  have cauchy := sq_sum_le_card_mul_sum_sq (s := (univ : Finset V)) (f := deg L S)
  rw [card_univ,total] at cauchy
  have cs : T^2≤Vn*(T+Z) := cauchy.trans (Nat.mul_le_mul_left _ (pairs_le L S lin))
  have twice : 2*Vn≤T := large.trans st
  have gain : T^2≤2*Vn*Z := by nlinarith [Nat.mul_le_mul_right T twice]
  have sqs := Nat.pow_le_pow_left st 2
  by_contra! neg
  have all := sum_lt_sum_of_nonempty hS neg
  simp only [sum_const,smul_eq_mul,← mul_sum] at all
  change 2*Vn*Z < #S*(a^2*#S) at all
  nlinarith

end LinearLeafPivot
