import ClosureSystems.RestrictedWindowOrder

/-! Index an induced row order by the actual row subtype. -/
open Finset FarStarEntropy RestrictedWindowOrder
namespace PoolOrderRestriction
variable {I A : Type} [DecidableEq I] [Fintype A]
def collect (Q : Finset I) : List I → List Q
  | [] => []
  | q::qs => if h:q∈Q then ⟨q,h⟩::collect Q qs else collect Q qs
lemma back (Q : Finset I) (is : List I) :
    (collect Q is).map Subtype.val=is.filter (fun q => decide (q∈Q)) := by
  induction is with
  | nil => rfl
  | cons i rest ih => by_cases h : i∈Q <;> simp [collect,h,ih]
theorem nodup (Q : Finset I) (is : List I) (nd : is.Nodup) : (collect Q is).Nodup := by
  have h : ((collect Q is).map Subtype.val).Nodup := by rw [back]; exact nd.filter _
  exact h.of_map _
theorem full (Q : Finset I) (is : List I) (allq : Q⊆is.toFinset) : (collect Q is).toFinset=univ := by
  apply eq_univ_of_forall; intro q
  have h : q.val∈(collect Q is).map Subtype.val := by
    rw [back]; exact List.mem_filter.mpr ⟨List.mem_toFinset.mp (allq q.property),by simp⟩
  obtain ⟨v,hv,e⟩ := List.mem_map.mp h
  exact List.mem_toFinset.mpr ((Subtype.ext e : v=q) ▸ hv)
theorem ordered_eq (Q : Finset I) (x : I → A → Bool) (b : I → ℝ) (is : List I) (m : A → ℝ) :
    ordered x b (is.filter (fun i => decide (i∈Q))) m=
    ordered (fun (q : Q) a => x q.val a) (fun q : Q => b q.val) (collect Q is) m := by
  rw [← back,mapOrder]

end PoolOrderRestriction
