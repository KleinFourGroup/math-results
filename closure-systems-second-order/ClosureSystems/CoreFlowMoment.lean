import Mathlib

/-! For a matrix of nonnegative incidence weights let i and o be its
column and row sums. On rows with o at least a half, the reciprocal
of sum w*i is summable by four times the number of columns. -/
open Finset
open scoped Classical
namespace CoreFlowMoment
variable {P Q : Type*} [Fintype P] [Fintype Q]
variable (w : P → Q → ℝ)
noncomputable def incoming (q : Q) := ∑ p, w p q
noncomputable def outgoing (p : P) := ∑ q, w p q
noncomputable def moment (p : P) := ∑ q, w p q*incoming w q
noncomputable def share (p : P) := ∑ q, w p q/incoming w q

omit [Fintype Q] in
lemma incoming_nonneg (hw : ∀ p q, 0 ≤ w p q) (q : Q) : 0 ≤ incoming w q :=
  sum_nonneg (fun p _ => hw p q)

lemma cauchy (hw : ∀ p q, 0 ≤ w p q) (p : P) : (outgoing w p)^2 ≤ moment w p*share w p := by
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun q _ => mul_nonneg (hw p q) (incoming_nonneg w hw q))
    (fun q _ => div_nonneg (hw p q) (incoming_nonneg w hw q))
  intro q _
  by_cases zero : incoming w q=0
  · have s : w p q ≤ incoming w q := single_le_sum (fun a (_ : a∈(univ : Finset P)) => hw a q) (mem_univ p)
    have e : w p q=0 := le_antisymm (s.trans zero.le) (hw p q)
    simp [e]
  · field_simp; apply le_rfl

lemma per (hw : ∀ p q, 0 ≤ w p q) {p : P} (sat : 1/2 ≤ outgoing w p) :
    0 < moment w p ∧ 1/moment w p ≤ 4*share w p := by
  have cs := cauchy w hw p
  have pos : 0 ≤ moment w p := sum_nonneg (fun q _ => mul_nonneg (hw p q) (incoming_nonneg w hw q))
  have strict : 0 < moment w p := by
    by_contra! nonpos
    rw [le_antisymm nonpos pos,zero_mul] at cs
    nlinarith [sq_nonneg (outgoing w p-1/2)]
  refine ⟨strict,(div_le_iff₀ strict).mpr ?_⟩
  nlinarith [sq_nonneg (outgoing w p-1/2)]

theorem reciprocal (hw : ∀ p q, 0 ≤ w p q) (G : Finset P)
    (sat : ∀ p ∈ G, 1/2 ≤ outgoing w p) : (∑ p ∈ G, 1/moment w p) ≤ 4*(Fintype.card Q:ℝ) := by
  have b := sum_le_sum (fun p hp => (per w hw (sat p hp)).2)
  rw [← mul_sum] at b
  apply b.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have sh (p : P) : 0 ≤ share w p := sum_nonneg (fun q _ => div_nonneg (hw p q) (incoming_nonneg w hw q))
  apply (sum_le_sum_of_subset_of_nonneg (subset_univ G) (fun p _ _ => sh p)).trans
  unfold share
  rw [sum_comm]
  calc _ ≤ ∑ _q : Q, (1:ℝ) := by
          apply sum_le_sum; intro q _; rw [← sum_div]
          change incoming w q/incoming w q ≤ 1
          by_cases zero : incoming w q=0 <;> simp [zero]
       _ = _ := by simp

end CoreFlowMoment
