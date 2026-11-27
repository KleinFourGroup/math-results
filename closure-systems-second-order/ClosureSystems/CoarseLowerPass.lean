import ClosureSystems.CoarseFamilies
import ClosureSystems.CoarsePassBound
/-! The lower-site pass counts every admissible generator family.
A positive names a true witness and removes every distant site
violating it; a negative removes just the query. -/
open Finset Real CoarseFamilies ForcedFibres
open scoped Classical
namespace CoarseLowerPass
variable {α : Type*} [Fintype α] [DecidableEq α]

lemma yesSubset (C : Family α) (p : Finset α) (y : α) :
    lowerYes C p y ⊆ C.erase p := sdiff_subset

lemma consumed (C : Family α) (p : Finset α) (y : α) :
    #(lowerYes C p y)+#(exceptions C p y)=#(C.erase p) := by
  have sub : exceptions C p y ⊆ C.erase p := by
    intro q h; obtain ⟨hc,hpq,_,_⟩ := mem_filter.mp h
    exact mem_erase.mpr ⟨hpq.ne.symm,hc⟩
  exact card_sdiff_add_card_eq_card sub

theorem pass (C : Family α) (W : Names α) {D : ℕ} (hd : 0<D) (hn : 0<Fintype.card α)
    {base : ℝ} (leaf : ∀ S⊆C,(∀ p∈S,∃ y∈W p,#(exceptions S p y)≤D) →
      (#(good S W):ℝ) ≤ exp base) :
    (#(good C W):ℝ) ≤ exp (base+1/(Fintype.card α:ℝ)^2*#C+
      (3*log (Fintype.card α)/D)*#C) := by
  classical
  let n := Fintype.card α
  have nr : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  apply CoarsePassBound.bound (ι:=α) (n:=n) (D:=D) (fun S : Family α => #S) (fun S => #S)
    (fun S => (#(good S W):ℝ)) (fun S => S⊆C) (by positivity)
    (div_nonneg (mul_nonneg (by norm_num) (log_nonneg nr)) (Nat.cast_nonneg _))
    (CoarsePassBound.price hn hd) _ C Subset.rfl
  intro S sub
  by_cases stop : ∀ p∈S,∃ y∈W p,#(exceptions S p y)≤D
  · exact Or.inl (leaf S sub stop)
  push_neg at stop
  obtain ⟨p,hp,bad⟩ := stop
  have neg := card_erase_lt_of_mem hp
  have loss (y) (hy : y∈W p) := consumed S p y
  refine Or.inr ⟨S.erase p,W p,lowerYes S p,(erase_subset ..).trans sub,?_,neg,?_,?_,?_,?_,?_⟩
  · exact fun y _ => (yesSubset S p y).trans ((erase_subset ..).trans sub)
  · exact fun y _ => (card_le_card (yesSubset S p y)).trans_lt neg
  · exact neg.le
  · intro y hy; have h := loss y hy; have ex := bad y hy; omega
  · exact card_le_univ _
  · exact_mod_cast lower_split S W p

end CoarseLowerPass
