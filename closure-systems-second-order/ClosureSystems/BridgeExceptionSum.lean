import ClosureSystems.SoftEndpointBridge

/-! # All bridge omissions paid by the actual source visits

An early visit whose label is absent from its later live endpoint can only
use that source's fixed exception list. Use each member at its own rank
across all the endpoint heights, including when the early cutoff changes.
-/
open Finset ChainModel StoppedDyadCharge AcquiredPointLift ChangingWitnesses SoftEndpointBridge
open scoped Classical
namespace BridgeExceptionSum
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem bound (C : Family α) (lab : Finset α → Option α) (name : Finset α → α)
    (hname : ∀ u ∈ C, lab u=some (name u)) (ts : Finset ℕ) (early : ℕ → ℕ)
    {lo l F : ℕ} (hl : 2 ≤ l) (gap : ∀ t ∈ ts, early t+l ≤ t)
    (rank : ∀ t ∈ ts, t ≤ Fintype.card α) {D : ℝ} (hD : 0<D)
    (choose : ∀ u ∈ C, ∀ t ∈ ts, #u+l ≤ t → D ≤ ((Fintype.card α-#u).choose (t-#u):ℝ))
    (hF : ∀ u ∈ C, #(PoolChain.midExc C lab u) ≤ F) :
    ∑ t ∈ ts, count (fun τ => pre τ t ∈ C ∧ missed C name lo (early t) t (pre τ)) ≤
      (F:ℝ)/D * ∑ u ∈ C, count (fun τ => pre τ #u=u) := by
  let event (u : Finset α) (t : ℕ) (τ : Ordering α) :=
    pre τ #u=u ∧ pre τ t ∈ PoolChain.midExc C lab u
  have cover (t : ℕ) (ht : t ∈ ts) :
      count (fun τ => pre τ t ∈ C ∧ missed C name lo (early t) t (pre τ)) ≤
      ∑ u ∈ C, if #u+l ≤ t then count (event u t) else 0 := by
    have price := StoppedEndpointCover.count_le_sum C
      (fun τ => pre τ t ∈ C ∧ missed C name lo (early t) t (pre τ)) (fun _ => False)
      (fun u τ => #u+l ≤ t ∧ event u t τ) (by
        intro τ h
        obtain ⟨hC,a,ha,hu,hmiss⟩ := h
        have sep : a+l ≤ t := (Nat.add_le_add_right (mem_Icc.mp ha).2 l).trans (gap t ht)
        have hua := card_pre τ (show a ≤ Fintype.card α by have := rank t ht; omega)
        have hqt := card_pre τ (rank t ht)
        refine Or.inr ⟨pre τ a,hu,by omega,by rw [hua],?_⟩
        simp only [PoolChain.midExc,PoolChain.exc,mem_filter]
        refine ⟨⟨hC,ssubset_of_subset_of_ne (PoolChain.pre_mono τ (by omega)) (by intro he; rw [he,hqt] at hua; omega),?_⟩,by omega⟩
        intro y he
        have := Option.some.inj ((hname _ hu).symm.trans he)
        simpa only [← this] using hmiss)
    rw [show count (fun _ : Ordering α => False)=0 by simp [count],zero_add] at price
    apply price.trans_eq
    apply sum_congr rfl
    intro u _
    by_cases h : #u+l ≤ t <;> simp [h,count]
  have per (u : Finset α) (hu : u ∈ C) :
      ∑ t ∈ ts, (if #u+l ≤ t then count (event u t) else 0) ≤
        (F:ℝ)/D * count (fun τ => pre τ #u=u) := by
    rw [← sum_filter]
    have list := StoppedExceptions.list_bound (PoolChain.midExc C lab u) (fun _ => True) (u := u) rfl
      (fun _ _ _ => Iff.rfl) (ts.filter (fun t => #u+l ≤ t)) (fun t ht =>
        ⟨by have := (mem_filter.mp ht).2; omega,rank t (mem_filter.mp ht).1⟩) hD
      (fun t ht => choose u hu t (mem_filter.mp ht).1 (mem_filter.mp ht).2)
    simp only [true_and,and_true] at list
    apply list.trans
    rw [show (F:ℝ)/D*count (fun τ => pre τ #u=u) = (F:ℝ)*(count (fun τ => pre τ #u=u)/D) by ring]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hF u hu) (by unfold count; positivity)
  refine (sum_le_sum cover).trans ?_
  rw [sum_comm,mul_sum]
  exact sum_le_sum per

end BridgeExceptionSum
