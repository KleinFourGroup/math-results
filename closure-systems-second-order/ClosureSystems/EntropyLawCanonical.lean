import ClosureSystems.FarStarEntropy

open Finset FarStarEntropy
open scoped Classical
namespace EntropyLawCanonical
variable {A X : Type*} [Fintype A]
noncomputable def law (f : A → X) (m : A → ℝ) (x : X) :=
  ∑ a, if f a=x then m a else 0
theorem eq_law [DecidableEq X] (f : A → X) (m : A → ℝ) :
    atSymbol f m=law f m := by
  funext x; apply sum_congr rfl; intro a _
  by_cases h : f a=x <;> simp [h]
end EntropyLawCanonical
