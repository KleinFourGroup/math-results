import ClosureSystems.AveragedGapLevel

/-! The empty-past and acquired-label terms of the single-site variance,
in the same endpoint normalization as the full gap bound. -/
open Finset ChainModel StoppedDyadCharge AcquiredPointLift ChangingWitnesses
open PivotPool PsiSplit PivotAverages SingletonEvents AveragedGapLevel
open scoped Classical
namespace SingletonCredits
variable {α : Type*} [Fintype α] [DecidableEq α]

noncomputable def total (C : Family α) (lab : Finset α → Option α) (x : Finset α → α)
    (b H t : ℕ) (f : Finset α → ℝ) :=
  ∑ τ ∈ univ.filter (fun τ : Ordering α => terminal C x (good C lab b H) t (pre τ b) (pre τ)), f (pre τ b)

theorem empty (C : Family α) (lab : Finset α → Option α) (x : Finset α → α)
    {b H t : ℕ} (bt : b≤t) (ht : t≤Fintype.card α) :
    total C lab x b H t (hP C b) =
      count (fun τ => GoodPivotCredit.emptyPast C b (pre τ) ∧
        terminal C x (good C lab b H) t (pre τ b) (pre τ)) := by
  let P := fun (_ : Finset α) => GoodPivotCredit.emptyPast C b
  have h := integrate (bt.trans ht) P (terminal C x (good C lab b H) t)
    (fun _ f g e => by unfold P GoodPivotCredit.emptyPast
                       exact forall_congr' (fun i => forall_congr' (fun hi => by rw [e i (mem_Icc.mp hi).2])))
    (terminal_future C x _ bt)
  have eq (v : Finset α) : hP C b v=prob b v (P v) := by
    unfold hP prob count P GoodPivotCredit.emptyPast
    congr 2
    apply congrArg card
    ext τ; simp
  simpa only [total,eq,P] using h

theorem good_dyad (C : Family α) (lab : Finset α → Option α) (x : Finset α → α)
    (hx : ∀ v, #(W C lab v)=1 → W C lab v={x v})
    {b z t₁ t₂ H : ℕ} (hz : 0<z) (hb : b<t₁) (ht : t₁ ≤ t₂) (hH : t₂ ≤ H)
    (hm : H ≤ Fintype.card α) (width : t₂-b ≤ 2*z) {r : ℝ} (hr : r<1) (ret : Returns C 0 H r) :
    ∑ t ∈ Icc t₁ t₂, (Fintype.card α:ℝ)/(z:ℝ)^2 * total C lab x b H t (hP C b) ≤
      4*(Fintype.card α:ℝ)/((Fintype.card α-b:ℕ):ℝ)/(1-r)/(z:ℝ)*
        count (fun τ => GoodPivotCredit.emptyPast C H (pre τ)) := by
  let V := (powersetCard b (univ : Finset α)).filter (good C lab b H)
  have hv {v : Finset α} (h : v ∈ V) := (mem_powersetCard.mp (mem_filter.mp h).1).2
  have inc {v : Finset α} (h : v ∈ V) : x v ∉ v := by
    have eq := hx v (mem_filter.mp h).2.2
    exact (mem_filter.mp (eq ▸ mem_singleton_self (x v) : x v ∈ W C lab v)).2.1
  have bound := GoodPivotCredit.dyad C V x (fun _ h => hv h) (fun _ h => inc h)
    (fun _ h => (mem_filter.mp h).2.1) hz hb ht hH hm width hr ret
  rw [sum_comm (s := V) (t := Icc t₁ t₂)] at bound
  apply le_trans _ bound
  apply sum_le_sum; intro t h
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have bt : b≤t := by have := (mem_Icc.mp h).1; omega
  have tg := ((mem_Icc.mp h).2.trans hH).trans hm
  rw [empty C lab x bt tg, sum_sites V b _ (fun τ hit => mem_filter.mpr
    ⟨mem_powersetCard.mpr ⟨subset_univ _,card_pre τ (bt.trans tg)⟩,hit.2.1⟩)]
  apply le_of_eq
  apply sum_congr rfl; intro v hV
  apply count_congr; intro τ
  by_cases e : pre τ b=v
  · simp [e,terminal,(mem_filter.mp hV).2]
  · simp [e]

def pastAcq (C : Family α) (lab : Finset α → Option α) (b : ℕ) (v : Finset α) (f : Path α) :=
  ∃ i ∈ Icc 0 b, f i ∈ C ∧ (lab (f i)=none ∨ ∃ y, lab (f i)=some y ∧ y ∈ v)

theorem acquired (C : Family α) (lab : Finset α → Option α) (name x : Finset α → α)
    (hn : ∀ u ∈ C, lab u=some (name u)) {k w H t : ℕ} (ht : t≤Fintype.card α)
    (bt : PaperVarianceBand.pivot k w t≤t) :
    total C lab x (PaperVarianceBand.pivot k w t) H t (eP C lab (PaperVarianceBand.pivot k w t)) ≤
      count (NestedWitnessVariance.acquiredAt C lab k w t) := by
  let b := PaperVarianceBand.pivot k w t
  let P := pastAcq C lab b
  have h := integrate (bt.trans ht) P (terminal C x (good C lab b H) t) (fun v f g e => by
    unfold P pastAcq
    apply exists_congr; intro i
    constructor <;> rintro ⟨hi,h⟩
    · exact ⟨hi,e i (mem_Icc.mp hi).2 ▸ h⟩
    · exact ⟨hi,e i (mem_Icc.mp hi).2 ▸ h⟩) (terminal_future C x _ bt)
  have eq (v : Finset α) : eP C lab b v=prob b v (P v) := by
    unfold eP prob count P pastAcq
    congr 2
    apply congrArg card
    ext τ; simp
  change total C lab x b H t (eP C lab b) ≤ _
  unfold total
  simp only [eq]
  rw [h]
  unfold count
  apply Nat.cast_le.mpr; apply card_le_card
  intro τ hτ
  obtain ⟨⟨i,hi,live,acq⟩,ok,_,endLive⟩ := (mem_filter.mp hτ).2
  refine mem_filter.mpr ⟨mem_univ _,endLive,ok.2.ge,i,(mem_Icc.mp hi).2,live,?_⟩
  rcases acq with no|yes
  · rw [hn _ live] at no; contradiction
  · exact yes

end SingletonCredits
