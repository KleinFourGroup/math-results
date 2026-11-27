import ClosureSystems.CutVarianceCases
import ClosureSystems.CleanupPrice

/-! Converting a conditional mass, selected at the actual pivot and
multiplied by its endpoint test, to the unconditioned joint event. -/
open Finset ChainModel StoppedDyadCharge AcquiredPointLift ChangingWitnesses
open CutVarianceCases CleanupRequirements CleanupPrice
open scoped Classical
namespace PivotAverages
variable {α : Type*} [Fintype α] [DecidableEq α]

noncomputable def prob (b : ℕ) (v : Finset α) (P : Path α → Prop) [DecidablePred P] :=
  count (fun τ => pre τ b=v ∧ P (pre τ)) / count (fun τ => pre τ b=v)

theorem integrate {b : ℕ} (hb : b ≤ Fintype.card α)
    (P Q : Finset α → Path α → Prop) [∀ v, DecidablePred (P v)] [∀ v, DecidablePred (Q v)]
    (hp : ∀ v, Past (P v) b) (hq : ∀ v, Future (Q v) b) :
    ∑ τ ∈ univ.filter (fun τ : Ordering α => Q (pre τ b) (pre τ)),
      prob b (pre τ b) (P (pre τ b)) =
      count (fun τ => P (pre τ b) (pre τ) ∧ Q (pre τ b) (pre τ)) := by
  let V := powersetCard b (univ : Finset α)
  have valid (τ : Ordering α) : pre τ b ∈ V := mem_powersetCard.mpr ⟨subset_univ _,card_pre τ hb⟩
  rw [sum_sites V b _ (fun τ _ => valid τ),
    ← sum_fiberwise_of_maps_to (fun τ (_ : τ ∈ univ.filter (fun σ : Ordering α => Q (pre σ b) (pre σ))) => valid τ)]
  apply sum_congr rfl
  intro v hv
  let S := (univ.filter (fun τ : Ordering α => Q (pre τ b) (pre τ))).filter (fun τ => pre τ b=v)
  have hV := (mem_powersetCard.mp hv).2
  have each (τ : Ordering α) (h : τ ∈ S) :
      prob b (pre τ b) (P (pre τ b)) = prob b v (P v) := by rw [(mem_filter.mp h).2]
  have cardS : (#S:ℝ) = count (fun τ => pre τ b=v ∧ Q v (pre τ)) := by
    unfold count
    congr 1
    apply congrArg card
    ext τ
    simp only [S,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨q,e⟩; exact ⟨e,e ▸ q⟩
    · rintro ⟨e,q⟩; exact ⟨e ▸ q,e⟩
  have eq := history_factor hV (P v) (Q v) (hp v) (hq v)
  have den := (site_positive hV).ne'
  rw [sum_congr rfl each,sum_const,nsmul_eq_mul,cardS]
  calc
    _ = count (fun τ => pre τ b=v ∧ P v (pre τ) ∧ Q v (pre τ)) := by
      rw [eq,prob]; ring
    _ = _ := count_congr _ _ (fun τ => by by_cases e : pre τ b=v <;> simp [e])

def pastBit (C : Family α) (lab : Finset α → Option α) (b J : ℕ) (v : Finset α) (f : Path α) :=
  ∃ x ∉ v, PivotCut.bit (PivotPool.F C lab x) b J f=1

theorem bad_total (C : Family α) (lab : Finset α → Option α) (b H J t : ℕ)
    (hb : b ≤ Fintype.card α) :
    (∑ τ ∈ univ.filter (fun τ : Ordering α => pre τ t ∈ C ∧ BadPivotFuture.bad C b H (pre τ b)),
      sumVar C lab b J (pre τ b) (pre τ t)) ≤
      (Fintype.card α:ℝ)*count (BadPivotBits.positive C lab b H J) := by
  let P := pastBit C lab b J
  let Q := fun (v : Finset α) (_ : Path α) => BadPivotFuture.bad C b H v
  let allBad := univ.filter (fun τ : Ordering α => Q (pre τ b) (pre τ))
  let live := univ.filter (fun τ : Ordering α => pre τ t ∈ C ∧ BadPivotFuture.bad C b H (pre τ b))
  have int := integrate hb P Q (fun v f g e => by
    unfold P pastBit
    apply exists_congr; intro x
    rw [PivotCut.bit_dep _ (Nat.sub_le b J) f g e]) (fun _ _ _ _ => Iff.rfl)
  have posEq : count (fun τ => P (pre τ b) (pre τ) ∧ Q (pre τ b) (pre τ)) =
      count (BadPivotBits.positive C lab b H J) := count_congr _ _ (fun _ => and_comm)
  rw [posEq] at int
  have per (τ : Ordering α) (hτ : τ ∈ live) :
      sumVar C lab b J (pre τ b) (pre τ t) ≤ (Fintype.card α:ℝ)*prob b (pre τ b) (P (pre τ b)) := by
    have bad := (mem_filter.mp hτ).2.2
    refine (bad_bound C lab b H J _ _ bad).trans_eq ?_
    unfold badProb prob
    congr 2
    apply count_congr
    intro σ
    by_cases e : pre σ b=pre τ b
    · simp only [e,BadPivotBits.positive,bad,true_and,P,pastBit]
    · simp [e]
  have bound := sum_le_sum per
  rw [← mul_sum] at bound
  apply bound.trans
  rw [← int]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply sum_le_sum_of_subset_of_nonneg (fun τ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.2⟩)
  intro τ _ _; unfold prob count; positivity

end PivotAverages
