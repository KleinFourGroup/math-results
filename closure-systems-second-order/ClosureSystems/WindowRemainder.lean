import ClosureSystems.WindowEntropyBudget

/-! Expand the conditional deterministic budget. Every retained mixed-column
term cancels exactly against the mask price on the same upper-set outcome. -/
open Finset Real WindowLeafPrices WindowEntropyBudget
open scoped Classical
namespace WindowRemainder
variable {P Q A : Type*} [Fintype P] [Fintype Q] [DecidableEq P] [Fintype A]

noncomputable def income (z : P → Q → ℝ) (H : Finset P) := ∑ p ∈ H, ∑ q, z p q
noncomputable def atyp (z : P → Q → ℝ) (slack : Q → ℝ) := univ.filter (fun q => weight z slack q < 1/2)

theorem expand (z : P → Q → ℝ) (H : Finset P) (slack : Q → ℝ) (η V : ℝ) :
    remainder z H slack η V+(∑ q, retained z H η q)=
      (∑ q, slack q)+income z H+V*#(atyp z slack) := by
  unfold remainder income inHub atyp
  simp only [sum_add_distrib,sum_sub_distrib,← sum_filter,sum_const,nsmul_eq_mul]
  rw [sum_comm (f := fun q p => z p q)]; ring

theorem cancel (z : P → Q → ℝ) (f : A → Finset P) (m : A → ℝ) (slack : Q → ℝ) (η V : ℝ) :
    (∑ a, m a*remainder z (f a) slack η V)+(∑ a, m a*(∑ q, retained z (f a) η q))=
      SplitEntropy.mass m*((∑ q, slack q)+V*#(atyp z slack))+(∑ a, m a*income z (f a)) := by
  unfold SplitEntropy.mass
  rw [sum_mul,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl; intro a _
  rw [← mul_add,expand]; ring

end WindowRemainder
