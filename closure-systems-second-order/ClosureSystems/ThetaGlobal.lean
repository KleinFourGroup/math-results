import ClosureSystems.SharpGlobalTransfer
import ClosureSystems.LowerNearRow
/-! Conjecture Θ for the original count of labelled intersection-closed
families. On every sufficiently large ground set the excess over the
middle rank lies between K/(n+2) and CK/n for an absolute C. -/
open Real G2Product SharpGlobalTransfer
namespace ThetaGlobal

theorem even_bound {n k : ℕ} (ev : n=2*k) (big : start≤n) :
    logb 2 (Davis.N n:ℝ)-(n.choose k:ℝ) ≤ (n.choose k:ℝ)*evenConstant/n := by
  apply SharpGlobalTransfer.even_bound ev big
  intro a
  exact LowerNearRow.near (α:=Fin n) (Fintype.card_fin n) ((le_max_left _ _).trans big)

theorem theta : ∃ (n₀ : ℕ) (C : ℝ), 0<C ∧ ∀ n≥n₀,
    let K : ℝ := n.choose (n/2)
    K+K/(n+2) ≤ logb 2 (Davis.N n:ℝ) ∧ logb 2 (Davis.N n:ℝ) ≤ K+C*K/n :=
  SharpGlobalTransfer.theta (fun ev big => even_bound ev big)

end ThetaGlobal
