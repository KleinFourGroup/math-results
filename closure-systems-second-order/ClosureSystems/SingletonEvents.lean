import ClosureSystems.PivotAverages

/-! Replacing the three conditional terms at actual singleton pivots by
events on the same full ordering. The cleanup retains the label at its
endpoint, including when the singleton changes between two heights. -/
open Finset ChainModel StoppedDyadCharge AcquiredPointLift ChangingWitnesses
open PivotPool PivotCut PsiSplit PivotAverages CleanupRequirements CleanupPrice
open scoped Classical
namespace SingletonEvents
variable {α : Type*} [Fintype α] [DecidableEq α]

def deletedPast (C : Family α) (lab : Finset α → Option α) (x : Finset α → α)
    (b : ℕ) (v : Finset α) (f : Path α) :=
  ∃ j ∈ Icc 0 b, f (b-j) ∈ F C lab (x v) \ clean (F C lab (x v)) v

def terminal (C : Family α) (x : Finset α → α) (pick : Finset α → Prop)
    (t : ℕ) (v : Finset α) (f : Path α) := pick v ∧ x v ∈ f t ∧ f t ∈ C

omit [Fintype α] [DecidableEq α] in
lemma terminal_future (C : Family α) (x : Finset α → α) (pick : Finset α → Prop)
    {b t : ℕ} (hbt : b≤t) (v : Finset α) : Future (terminal C x pick t v) b := by
  intro f g e; unfold terminal; rw [e t hbt]

theorem cleanup_level (C : Family α) (lab : Finset α → Option α) (name x : Finset α → α)
    (hn : ∀ u ∈ C, lab u=some (name u) ∧ name u ∉ u) (pick : Finset α → Prop)
    {b t : ℕ} (hbt : b≤t) (ht : t≤Fintype.card α) :
    (∑ τ ∈ univ.filter (fun τ : Ordering α => terminal C x pick t (pre τ b) (pre τ)),
      pJ (F C lab (x (pre τ b)) \ clean (F C lab (x (pre τ b))) (pre τ b)) b 0 (pre τ b)) ≤
      ∑ u ∈ C, count (event C name u t) := by
  let P := deletedPast C lab x b
  let Q := terminal C x pick t
  have h := integrate (hbt.trans ht) P Q (fun v f g e => by
    unfold P deletedPast; apply exists_congr; intro j
    rw [e (b-j) (Nat.sub_le b j)]) (terminal_future C x pick hbt)
  have eq (v : Finset α) : pJ (F C lab (x v) \ clean (F C lab (x v)) v) b 0 v =
      prob b v (P v) := by
    unfold pJ prob count P deletedPast
    congr 2
    apply congrArg card
    ext τ
    simp
  simp only [eq]
  rw [h]
  have cover := StoppedEndpointCover.count_le_sum C
    (fun τ => P (pre τ b) (pre τ) ∧ Q (pre τ b) (pre τ)) (fun _ => False)
    (fun u => event C name u t) (by
      intro τ hit
      obtain ⟨⟨j,hj,hu⟩,_,hx,live⟩ := hit
      have sub := PoolChain.pre_mono τ (Nat.sub_le b j)
      obtain ⟨hc,nx,q,hq,subq⟩ := dirty C lab name hn hu sub
      have rk := card_pre τ (i := b-j) ((Nat.sub_le b j).trans (hbt.trans ht))
      exact Or.inr ⟨pre τ (b-j),hc,by rw [rk],live,nx ▸ hx,q,hq,subq.trans (PoolChain.pre_mono τ hbt)⟩)
  simpa [show count (fun _ : Ordering α => False)=0 by simp [count]] using cover

theorem cleanup_sum (C : Family α) (lab : Finset α → Option α) (name : Finset α → α)
    (hn : ∀ u ∈ C, lab u=some (name u) ∧ name u ∉ u) (marks : Finset α → Finset α)
    (x : ℕ → Finset α → α) (pick : ℕ → Finset α → Prop) (b : ℕ → ℕ)
    {k w L : ℕ} (hw : 4≤w) (hL : 8*w≤L) (hg : k+L≤Fintype.card α)
    (ranks : ∀ u ∈ C, k≤#u) (ts : Finset ℕ) (ht : ∀ t ∈ ts, b t≤t ∧ t≤k+L)
    {r : ℝ} (hr : r<1) (ret : Returns C 0 (k+L) r) :
    (∑ t ∈ ts, (Fintype.card α:ℝ)/(PaperVarianceBand.scale k w t:ℝ)^2 *
      ∑ τ ∈ univ.filter (fun τ : Ordering α => terminal C (x t) (pick t) t (pre τ (b t)) (pre τ)),
        pJ (F C lab (x t (pre τ (b t))) \ clean (F C lab (x t (pre τ (b t)))) (pre τ (b t))) (b t) 0 (pre τ (b t))) ≤
      ∑ u ∈ C, count (fun τ => pre τ #u=u) *
        ((#(centers name (marks u) u):ℝ)*(cap (Fintype.card α) #u L 2 0/(1-r)) +
          ∑ q ∈ plain C name (marks u) u, cap (Fintype.card α) #u L 2 (min 4 #(q\u)-1)/(1-r)) := by
  have bd := sum_le_sum (s := ts) (fun t ht' => mul_le_mul_of_nonneg_left
    (cleanup_level C lab name (x t) hn (pick t) (ht t ht').1 ((ht t ht').2.trans hg))
    (show 0 ≤ (Fintype.card α:ℝ)/(PaperVarianceBand.scale k w t:ℝ)^2 by positivity))
  conv_rhs at bd => simp only [mul_sum]
  rw [sum_comm (s := ts) (t := C)] at bd
  apply bd.trans
  exact sum_le_sum (fun u hu => CleanupPrice.source C name (marks u) u (hn u hu).2 (ranks u hu)
    hw hL hg ts (fun t h => (ht t h).2) hr ret)

end SingletonEvents
