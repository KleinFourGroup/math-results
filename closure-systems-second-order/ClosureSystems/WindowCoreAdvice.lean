import ClosureSystems.FacetSampleCores

/-! Missed-window advice for actual lower sites, averaged over their
uniform exposed elements. Only the original weighted rank incidences
and capacity conditions are hypotheses. -/
open Finset CoreFlowMoment GoodCoreBudget FacetSampleCores
open scoped Classical
namespace WindowCoreAdvice
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem bound (P Q : Finset (Finset α)) (w : P → Q → ℝ)
    {a g j : ℕ} {c u : ℝ} (hu : 0 < u) (hc : 0 ≤ c)
    (rp : ∀ p ∈ P, #p=a+1) (rq : ∀ q ∈ Q, #q=a+2)
    (hw : ∀ p q, 0 ≤ w p q) (cap : ∀ p q, w p q ≤ c)
    (col : ∀ q, incoming w q ≤ 1) (row : ∀ p, outgoing w p ≤ 1)
    (edge : ∀ p q, 0 < w p q → p.val⊆q.val)
    (G : Finset P) (sat : ∀ p ∈ G, 1/2 ≤ outgoing w p) :
    (∑ p ∈ G, (#(missedWindows p.val (good P Q w u a g p) j):ℝ)/((a+1).choose j:ℝ)) ≤
      4*(#Q:ℝ)*(2*(Fintype.card α:ℝ)*u+c+c^2*Fintype.card α*g+c^2*(Fintype.card α:ℝ)^2/(j+1)) := by
  have h := missed_saturated P Q w (j := j) (g := g) hu hc rfl rp rq hw cap col row edge
    (fun q => lower_degree P q.val rp (rq q q.property) _ (fun p hp => edge p q (mem_filter.mp hp).2))
    (fun p => upper_degree Q p.val rq (rp p p.property) _ (fun q hq => edge p q (mem_filter.mp hq).2))
    G sat
  apply le_trans (le_of_eq ?_) h
  apply sum_congr rfl; intro p _
  rw [missed_eq p.val (rp p p.property)]
  simp [CoreMissCount.probability,rp p p.property,Nat.choose_succ_self_right]

end WindowCoreAdvice
