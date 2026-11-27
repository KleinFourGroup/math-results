import ClosureSystems.PaperLongSum
import ClosureSystems.PaperShortSum

/-! The complete finite gap inequality without a logarithmic loss. The
return bound follows from the stated incident degrees of the same pool. -/
open Finset ChainModel StoppedDyadCharge AcquiredPointLift ChangingWitnesses
open PivotPool PropVDyadic PaperLongLevel PaperShortSum PaperGapBudget PaperDyadSum
open scoped Classical
namespace SharpPoolGaps
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem bound (C : Family α) (name x : Finset α → α) (marks : Finset α → Finset α)
    (hout : ∀ u ∈ C, name u ∉ u)
    (hx : ∀ v, #(W C (fun u => some (name u)) v)=1 → W C (fun u => some (name u)) v={x v})
    {k w L F : ℕ} (even : Fintype.card α=2*k) (hm : 1024≤Fintype.card α)
    (sq : L^2≤Fintype.card α) (hw : 16≤w) (hL : 8*w≤L) (rk : ∀ u ∈ C, k≤#u ∧ #u≤k+L)
    (near : ∀ u ∈ C, 32*#(PoolChain.badUp C (fun u => some (name u)) u) ≤ Fintype.card α)
    (far : ∀ u ∈ C, #(PoolChain.midExc C (fun u => some (name u)) u)≤F)
    (hf : 256*F≤(Fintype.card α)^2) {ε : ℝ} (he : 0<ε) :
    (∑ τ : Ordering α, ((#((Icc k (k+L)).filter (fun a => pre τ a ∈ C))-1:ℕ):ℝ)) ≤
      (∑ u ∈ C, site u * (((ell k (8*w) #u:ℕ):ℝ)/((Fintype.card α-#u:ℕ):ℝ) + shortPrice C name marks u)) +
      (∑ t ∈ Icc k (k+L), rankFee (Fintype.card α) k t ε*live C t) +
      2/(Fintype.card α:ℝ)^4*((Fintype.card α).factorial:ℝ) +
      (1472/ε)*(135006/(Fintype.card α:ℝ)*((Fintype.card α).factorial:ℝ) +
        8/(w:ℝ)*count (fun τ => GoodPivotCredit.emptyPast C (k+L) (pre τ)) +
        ∑ u ∈ C, site u*cleanPrice C name marks L u) := by
  let lab := fun u => some (name u)
  have hn (u : Finset α) (hu : u ∈ C) : lab u=some (name u) ∧ name u ∉ u := ⟨rfl,hout u hu⟩
  have ret := NestedWitnessVariance.restart C lab even hm sq rk (fun u hu y hy => by
    have eq := Option.some.inj hy; exact eq ▸ hout u hu) near
    (fun u hu => (Nat.mul_le_mul_left 256 (far u hu)).trans hf)
  have short := PaperShortSum.sum C name marks hout even sq hw hL rk
  have long := PaperLongSum.sum C lab name x hn hx marks even hm sq hw hL rk far (by omega) ret he
  have split := PropV.gap_split C (lo := k) (H := k+L) (ell k (8*w)) (Dy k (k+L) w)
    (T₁ k w) (T₂ k (k+L) w) (A₀ k w) (cover (by omega))
  apply split.trans
  apply (add_le_add short long).trans_eq
  simp only [site,add_assoc]

end SharpPoolGaps
