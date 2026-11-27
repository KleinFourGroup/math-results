import ClosureSystems.CoarseFamilies
import ClosureSystems.CoarsePassBound
/-! One simultaneous upper pass tests both distances two and three.
The clipped number of possible labels decreases at every violating
lower site of a positive query, even if no lower site is deleted. -/
open Finset Real CoarseFamilies ForcedFibres
open scoped Classical
namespace CoarseUpperPass
variable {α : Type*} [Fintype α] [DecidableEq α]

def credit (C : Family α) (W : Names α) := ∑ p∈C,min 4 #(W p)
lemma credit_le (C : Family α) (W : Names α) : credit C W ≤ 4*#C := by
  calc
    _ ≤ ∑ _∈C,4 := sum_le_sum (fun p _ => min_le_left 4 #(W p))
    _ = _ := by simp [mul_comm]
lemma restrict_sub (W : Names α) (q p : Finset α) : CoarseFamilies.restrict W q p⊆W p := by
  unfold CoarseFamilies.restrict; split <;> simp
lemma upper_sub (C : Family α) (W : Names α) (q : Finset α) :
    upperYes C W q ⊆ C.erase q := filter_subset _ _
lemma credit_sub {C S : Family α} (sub : S⊆C) (W : Names α) : credit S W ≤ credit C W :=
  sum_le_sum_of_subset_of_nonneg sub (by intros; omega)

lemma consumed (C : Family α) (W : Names α) (q : Finset α) :
    credit (upperYes C W q) (CoarseFamilies.restrict W q)+#(risky C W q) ≤ credit C W := by
  classical
  have sum := credit_sub ((upper_sub C W q).trans (erase_subset ..)) (CoarseFamilies.restrict W q)
  apply le_trans (Nat.add_le_add_right sum _)
  unfold credit risky; rw [card_filter,←sum_add_distrib]
  apply sum_le_sum; intro p _
  split
  · rename_i hit
    obtain ⟨zone',miss⟩ := hit
    have sub := restrict_sub W q p
    have inq : CoarseFamilies.restrict W q p⊆q\p := by rw [CoarseFamilies.restrict,if_pos zone']; exact inter_subset_right
    have strict : CoarseFamilies.restrict W q p⊂W p := by
      apply ssubset_of_subset_of_ne sub
      intro eq; exact miss (eq ▸ inq.trans sdiff_subset)
    have l := card_lt_card strict
    have u := card_le_card inq
    rw [card_sdiff_of_subset zone'.1.le] at u
    have v := zone'.2.2; omega
  · simp only [add_zero]; exact min_le_min_left _ (card_le_card (restrict_sub W q p))

theorem pass (C : Family α) (W : Names α) {D : ℕ} (hd : 0<D) (hn : 0<Fintype.card α)
    (out : ∀ p∈C,∀ y∈W p,y∉p) (nonempty : ∀ p∈C,(W p).Nonempty)
    {base : ℝ} (leaf : ∀ S⊆C,∀ U : Names α,(∀ p∈S,U p⊆W p ∧ (U p).Nonempty) →
      (∀ q∈S,#(risky S U q)≤D) → (#(good S U):ℝ) ≤ exp base) :
    (#(good C W):ℝ) ≤ exp (base+1/(Fintype.card α:ℝ)^2*#C+
      (3*log (Fintype.card α)/D)*credit C W) := by
  classical
  let n := Fintype.card α
  have nr : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  let valid := fun x : Family α × Names α => x.1⊆C ∧ ∀ p∈x.1,x.2 p⊆W p ∧ (x.2 p).Nonempty
  apply CoarsePassBound.bound (ι:=Unit) (n:=n) (D:=D) (fun x : Family α × Names α => #x.1)
    (fun x => credit x.1 x.2) (fun x => (#(good x.1 x.2):ℝ)) valid
    (by positivity) (div_nonneg (mul_nonneg (by norm_num) (log_nonneg nr)) (Nat.cast_nonneg _))
    (CoarsePassBound.price hn hd) _ (C,W) ⟨Subset.rfl,fun p hp => ⟨Subset.rfl,nonempty p hp⟩⟩
  rintro ⟨S,U⟩ ⟨sub,ws⟩
  by_cases stop : ∀ q∈S,#(risky S U q)≤D
  · exact Or.inl (leaf S sub U ws stop)
  push_neg at stop; obtain ⟨q,hq,drop⟩ := stop
  let S' := upperYes S U q
  have smaller := upper_sub S U q
  have neg := card_erase_lt_of_mem hq
  refine Or.inr ⟨(S.erase q,U),{()},fun _ => (S',CoarseFamilies.restrict U q),?_,?_,neg,?_,?_,?_,?_,?_⟩
  · exact ⟨(erase_subset ..).trans sub,fun p hp => ws p (mem_of_mem_erase hp)⟩
  · intro i _; refine ⟨smaller.trans ((erase_subset ..).trans sub),?_⟩
    intro p hp
    exact ⟨(restrict_sub U q p).trans (ws p (mem_of_mem_erase (smaller hp))).1,(mem_filter.mp hp).2⟩
  · exact fun _ _ => (card_le_card smaller).trans_lt neg
  · exact credit_sub (erase_subset ..) U
  · intro i _; exact (Nat.add_le_add_left drop.le _).trans (consumed S U q)
  · simp only [card_singleton]; dsimp [n]; omega
  · simp only [sum_singleton]
    exact_mod_cast upper_split S U q (fun p hp y hy => out p (sub hp) y ((ws p hp).1 hy))

end CoarseUpperPass
