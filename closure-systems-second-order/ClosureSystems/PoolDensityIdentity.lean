import ClosureSystems.PaperLongLevel
import ClosureSystems.BinomRatio

/-! Exact density accounting on one uniform chain. The pool's cardinality
equals the incidence mass minus its binomial rank deficit. The incidence
mass is one visit per nonempty chain plus its consecutive gaps. -/
open Finset ChainModel StoppedDyadCharge AcquiredPointLift ChangingWitnesses PaperLongLevel
open scoped Classical
namespace PoolDensityIdentity
variable {α : Type*} [Fintype α] [DecidableEq α]

def hits (C : Family α) (k H : ℕ) (τ : Ordering α) := (Icc k H).filter (fun a => pre τ a ∈ C)
noncomputable def gaps (C : Family α) (k H : ℕ) :=
  ∑ τ : Ordering α, ((#(hits C k H τ)-1:ℕ):ℝ)
noncomputable def empty (C : Family α) (H : ℕ) :=
  count (fun τ => GoodPivotCredit.emptyPast C H (pre τ))
noncomputable def deficit (C : Family α) (k H : ℕ) :=
  ∑ a ∈ Icc k H, live C a*(1-((Fintype.card α).choose a:ℝ)/((Fintype.card α).choose k:ℝ))

lemma visits (C : Family α) (k H : ℕ) :
    ∑ a ∈ Icc k H, live C a = ∑ τ : Ordering α, (#(hits C k H τ):ℝ) := by
  simp only [live,count,hits,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  rw [sum_comm]

lemma inc (C : Family α) {k H : ℕ} (hH : H≤Fintype.card α)
    (rk : ∀ u ∈ C, k≤#u ∧ #u≤H) :
    (∑ a ∈ Icc k H, live C a*((Fintype.card α).choose a:ℝ)) =
      (#C:ℝ)*((Fintype.card α).factorial:ℝ) := by
  let m := Fintype.card α
  have level (a : ℕ) (ha : a ∈ Icc k H) : live C a*((Fintype.card α).choose a:ℝ) =
      ∑ u ∈ C.filter (fun u => #u=a), ((Fintype.card α).factorial:ℝ) := by
    unfold live
    rw [sum_sites (C.filter (fun u => #u=a)) a _ (fun τ h =>
      mem_filter.mpr ⟨h,card_pre τ ((mem_Icc.mp ha).2.trans hH)⟩),sum_mul]
    apply sum_congr rfl
    intro u hu
    obtain ⟨hc,hs⟩ := mem_filter.mp hu
    rw [count_congr _ (fun τ => pre τ a=u) (fun τ => ⟨And.left,fun h => ⟨h,h ▸ hc⟩⟩)]
    unfold count
    rw [level_count hs]
    have e := Nat.choose_mul_factorial_mul_factorial ((mem_Icc.mp ha).2.trans hH)
    exact_mod_cast (show a.factorial*(Fintype.card α-a).factorial*(Fintype.card α).choose a =
      (Fintype.card α).factorial by simpa only [mul_comm,mul_assoc,mul_left_comm] using e)
  rw [sum_congr rfl level,Finset.sum_fiberwise_of_maps_to (fun u hu => mem_Icc.mpr (rk u hu))]
  simp

theorem identity (C : Family α) {k H : ℕ} (hH : H≤Fintype.card α)
    (rk : ∀ u ∈ C, k≤#u ∧ #u≤H) :
    (#C:ℝ)*((Fintype.card α).factorial:ℝ)/((Fintype.card α).choose k:ℝ) =
      ((Fintype.card α).factorial:ℝ) - empty C H - deficit C k H + gaps C k H := by
  have zero (τ : Ordering α) : #(hits C k H τ)=0 ↔ GoodPivotCredit.emptyPast C H (pre τ) := by
    rw [card_eq_zero]
    constructor
    · intro z a ha mem
      have lo := (rk _ mem).1
      rw [card_pre τ ((mem_Icc.mp ha).2.trans hH)] at lo
      have h : a ∈ hits C k H τ := mem_filter.mpr ⟨mem_Icc.mpr ⟨lo,(mem_Icc.mp ha).2⟩,mem⟩
      simp [z] at h
    · intro hz
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨wa,mem⟩ := mem_filter.mp ha
      exact hz a (mem_Icc.mpr ⟨Nat.zero_le _,(mem_Icc.mp wa).2⟩) mem
  have path (τ : Ordering α) : (#(hits C k H τ):ℝ) =
      1 - (if GoodPivotCredit.emptyPast C H (pre τ) then 1 else 0) + ((#(hits C k H τ)-1:ℕ):ℝ) := by
    by_cases h : GoodPivotCredit.emptyPast C H (pre τ)
    · simp [h,(zero τ).mpr h]
    · have n : 1≤#(hits C k H τ) := Nat.one_le_iff_ne_zero.mpr (mt (zero τ).mp h)
      simp [h,Nat.cast_sub n]
  have v := visits C k H
  rw [sum_congr rfl (fun τ _ => path τ)] at v
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,card_orderings] at v
  have eh : (∑ τ : Ordering α, (if GoodPivotCredit.emptyPast C H (pre τ) then (1:ℝ) else 0))=empty C H := by
    unfold empty count
    simp only [card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  rw [eh] at v
  change _ = _ - _ + gaps C k H at v
  have inc' := congrArg (fun z : ℝ => z/((Fintype.card α).choose k:ℝ)) (inc C hH rk)
  rw [sum_div] at inc'
  unfold deficit
  simp only [mul_sub,mul_one,sum_sub_distrib,← mul_div_assoc]
  linarith

end PoolDensityIdentity
