import ClosureSystems.OrderedFilledLaw

/-! All distant neighbors of one source share a single observed witness.
Distances two and three may coexist. All sources use the complete pool
order; zero weights away from their actual neighbors cost nothing. -/
open Finset SplitEntropy FarStarEntropy WeightedRowReveal ForcedFibres BlockIndependent Real
open scoped Classical
namespace FilledDistantCharge
variable {α : Type} [Fintype α] [DecidableEq α]

lemma permitted_sum {I S : Type} [DecidableEq I] (f : I → ℝ) (ok : I → S → Bool)
    (is : List I) (nd : is.Nodup) (s : S) :
    permitted f ok is s=∑ i∈is.toFinset, if ok i s then f i else 0 := by
  induction is with
  | nil => simp [permitted]
  | cons i is ih => simp [permitted,List.nodup_cons.mp nd,ih (List.nodup_cons.mp nd).2]

theorem all_sources (C : Family α) (f : Finset α → Finset α → ℝ) (is : List (Finset α))
    (nd : is.Nodup) (full : is.toFinset=C) (m : Family α → ℝ) (hm : ∀ T,0 ≤ m T)
    (supp : ∀ T,m T≠0 → T⊆C) (outside : ∀ p∈C,∃ y,y∉p)
    (upper : ∀ p∈C,∀ q∈C,f p q≠0 → p⊂q) {c v : ℝ} (cp : 0≤c) (vp : 0≤v)
    (hw : ∀ p∈C,∀ q,0≤f p q) (cap : ∀ p∈C,∀ q,f p q≤c)
    (star : ∀ p∈C,∀ y∉p,(∑ q∈C,if y∈q then f p q else 0)≤v) :
    (∑ p∈C, ordered (fun q (T : Family α) => decide (q∈T)) (f p) is m)/log 2 ≤
      mass m*#C*(c*logb 2 (Fintype.card α+1)+v)+
      ∑ T,m T*(∑ p∈C, if ForcedAt (irr T) p then (∑ q∈C,f p q) else 0) := by
  have each (p : Finset α) (hp : p∈C) := filled_far_row p (f p) is C m hm supp (outside p hp)
    (fun q h => upper p hp q (full ▸ List.mem_toFinset.mpr h)) cp vp
    (sum_nonneg (s:=C) (fun q _ => hw p hp q)) (hw p hp) (cap p hp) (by
      intro y hy
      rw [permitted_sum _ _ _ nd,full]
      have atom (q : Finset α) : (if starOK p (f p) q (some y) then f p q else 0)=
          (if y∈q then f p q else 0) := by by_cases hz : f p q=0 <;> simp [starOK,hy,hz]
      simp_rw [atom]; exact star p hp y hy) (by simp [permitted_sum _ _ _ nd,full,starOK])
  have summed := sum_le_sum each
  rw [← sum_div] at summed
  apply summed.trans_eq
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,sum_mul]
  have move (p : Finset α) : (∑ T,if ForcedAt (irr T) p then m T else 0)*(∑ q∈C,f p q)=
      ∑ T,m T*(if ForcedAt (irr T) p then (∑ q∈C,f p q) else 0) := by
    rw [sum_mul]; apply sum_congr rfl; intro T _; by_cases h : ForcedAt (irr T) p <;> simp [h]
  simp only [sum_mul] at move
  simp_rw [move]; rw [sum_comm (s:=C)]; simp only [mul_sum]
  ring
end FilledDistantCharge
