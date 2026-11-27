import ClosureSystems.RawBridgeVariance

/-! # Integrating the unrelaxed bridge over the original endpoint row

The actual endpoint and pivot now appear in the same sum over orderings.
The cut can be independently averaged after this conversion.
-/
open Finset ChainModel StoppedDyadCharge AcquiredPointLift ChangingWitnesses
open SoftEndpointBridge RawBridgeVariance
open scoped Classical
namespace RawGapLevel
variable {α : Type*} [Fintype α] [DecidableEq α]

lemma sum_endpoints (C : Family α) {t : ℕ} (ht : t ≤ Fintype.card α)
    (P : Ordering α → Prop) [DecidablePred P] :
    ∑ w ∈ C.filter (fun w => #w=t), count (fun τ => pre τ t=w ∧ P τ) =
      count (fun τ => pre τ t ∈ C ∧ P τ) := by
  rw [sum_sites (C.filter (fun w => #w=t)) t (fun τ => pre τ t ∈ C ∧ P τ)
    (fun τ h => mem_filter.mpr ⟨h.1,card_pre τ ht⟩)]
  apply sum_congr rfl
  intro w hw
  apply count_congr
  exact fun τ => ⟨fun h => ⟨h.1,h.1 ▸ (mem_filter.mp hw).1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩

theorem integrate (C : Family α) (P M : Ordering α → Prop) [DecidablePred P] [DecidablePred M]
    (Φ : Finset α → Finset α → ℝ) {t b : ℕ} (hbt : b ≤ t) (ht : t ≤ Fintype.card α) {A c : ℝ}
    (each : ∀ w ∈ C.filter (fun w => #w=t), count (fun τ => pre τ t=w ∧ P τ)/count (fun τ => pre τ t=w) ≤
      A+c*((∑ D ∈ powersetCard (t-b) w, Φ w D)/(t.choose (t-b):ℝ)) +
        count (fun τ => pre τ t=w ∧ M τ)/count (fun τ => pre τ t=w)) :
    count (fun τ => pre τ t ∈ C ∧ P τ) ≤ A*count (fun τ => pre τ t ∈ C) +
      c*(∑ τ ∈ univ.filter (fun τ : Ordering α => pre τ t ∈ C), Φ (pre τ t) (pre τ t\pre τ b)) +
      count (fun τ => pre τ t ∈ C ∧ M τ) := by
  let Ct := C.filter (fun w => #w=t)
  let mass (w : Finset α) := count (fun τ => pre τ t=w)
  let avg (w : Finset α) := (∑ D ∈ powersetCard (t-b) w, Φ w D)/(t.choose (t-b):ℝ)
  have one (w : Finset α) (hw : w ∈ Ct) : count (fun τ => pre τ t=w ∧ P τ) ≤
      A*mass w+c*(mass w*avg w)+count (fun τ => pre τ t=w ∧ M τ) := by
    have pos : 0 < mass w := site_positive (mem_filter.mp hw).2
    have e := (div_le_iff₀ pos).mp (each w hw)
    change _ ≤ (A+c*avg w+count (fun τ => pre τ t=w ∧ M τ)/mass w)*mass w at e
    rw [add_mul,div_mul_cancel₀ _ pos.ne'] at e
    linarith
  have s := sum_le_sum one
  simp only [sum_add_distrib,← mul_sum] at s
  have all : (∑ w ∈ Ct, mass w) = count (fun τ => pre τ t ∈ C) := by
    simpa only [Ct,mass,and_true] using sum_endpoints C ht (fun _ => True)
  rw [all] at s
  have tow := DyadSum.reverse_tower C Φ hbt ht
  change (∑ w ∈ Ct, mass w*avg w) = _ at tow
  rw [tow] at s
  simpa only [Ct,sum_endpoints C ht] using s

theorem level (C : Family α) (lab : Finset α → Option α) (name : Finset α → α)
    (hname : ∀ u ∈ C, lab u=some (name u) ∧ name u ∉ u) {lo a₀ b s t J : ℕ}
    (ht : t ≤ Fintype.card α) (hbt : b<t) (hd : 3 ≤ t-b) (hs : 1 ≤ s) (hJ : s ≤ J)
    (hJa : J+a₀ ≤ b) (half : t-lo ≤ 2*(t-b)) {μ ε : ℝ} (hμ : 0<μ) (hε : 0<ε) :
    count (fun τ => pre τ t ∈ C ∧ ∃ a ∈ Icc lo a₀, pre τ a ∈ C) ≤
      2*(8*(((t-b:ℕ):ℝ)/(t:ℝ))+ε*μ)*count (fun τ => pre τ t ∈ C) +
      (2*(16/(ε*μ)))*(∑ τ ∈ univ.filter (fun τ : Ordering α => pre τ t ∈ C),
        charge C lab b J (((t-b-1+s:ℕ):ℝ)/(s:ℝ)) (pre τ b) (pre τ t)) +
      count (fun τ => pre τ t ∈ C ∧ missed C name lo a₀ t (pre τ)) := by
  let Φ (w D : Finset α) := charge C lab b J (((t-b-1+s:ℕ):ℝ)/(s:ℝ)) (w\D) w
  have h := integrate C (fun τ => ∃ a ∈ Icc lo a₀, pre τ a ∈ C)
    (fun τ => missed C name lo a₀ t (pre τ)) Φ hbt.le ht (A := 2*(8*(((t-b:ℕ):ℝ)/(t:ℝ))+ε*μ))
    (c := 2*(16/(ε*μ))) (fun w hw => by
      have e := one_site C lab name hname (mem_filter.mp hw).2 hbt hd hs hJ hJa half hμ hε
      unfold Φ
      linarith)
  simpa only [Φ,Finset.sdiff_sdiff_eq_self (PoolChain.pre_mono _ hbt.le)] using h

end RawGapLevel
