import ClosureSystems.PaperLongLevel
import ClosureSystems.PaperGapBudget
import ClosureSystems.BridgeExceptionSum

/-! On the whole dyadic cover the missed-source error is at most two
inverse fourth powers of the dimension. The other errors use the global
empty-chain budget or the actual marked incidences. -/
open Finset ChainModel StoppedDyadCharge AcquiredPointLift ChangingWitnesses
open PivotPool PropVDyadic PaperVarianceBand PaperDyadSum
open PaperLongLevel PaperGapBudget
open scoped Classical
namespace PaperLongSum
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem missed (C : Family α) (lab : Finset α → Option α) (name : Finset α → α)
    (hn : ∀ u ∈ C, lab u=some (name u)) {k w L F : ℕ}
    (even : Fintype.card α=2*k) (hm : 1024≤Fintype.card α) (sq : L^2≤Fintype.card α)
    (hw : 16≤w) (hL : 8*w≤L) (rk : ∀ u ∈ C, k≤#u ∧ #u≤k+L)
    (hF : ∀ u ∈ C, #(PoolChain.midExc C lab u)≤F) (hf : F≤(Fintype.card α)^2)
    (ret : Returns C 0 (k+L) (1/2)) :
    (∑ t ∈ times k w L, lost C name k w t) ≤
      2/(Fintype.card α:ℝ)^4 * ((Fintype.card α).factorial:ℝ) := by
  let m := Fintype.card α
  have small : 32*L≤Fintype.card α := by nlinarith [Nat.mul_le_mul_right L (show 32≤L by omega)]
  have mp : (0:ℝ) < (m:ℝ) := by exact_mod_cast (show 0 < m by dsimp [m]; omega)
  have sep (t : ℕ) (h : t ∈ times k w L) : k+scale k w t/8+16≤t := by
    obtain ⟨a,_⟩ := mem_Icc.mp h
    have z := (kOf_spec (lo := k) (t := t) (by omega : 0<8*w) (by omega : 8*w≤t-k)).1
    change scale k w t ≤ t-k at z
    omega
  have tail := VarianceBandConstants.tail hm (H := k+L) (by omega)
  have b := BridgeExceptionSum.bound C lab name hn (times k w L) (fun t => k+scale k w t/8)
    (lo := k) (l := 16) (by decide) sep (fun t h => by have := (mem_Icc.mp h).2; omega)
    (D := (m:ℝ)^6) (pow_pos mp _) (fun u hu t ht gap => by
      have := rk u hu
      have c := StoppedExceptions.choose_tail (m := Fintype.card α) gap (mem_Icc.mp ht).2 (by omega)
      exact_mod_cast tail.trans c) hF
  have sv := VarianceSourceSum.site_mass C (show k+L≤Fintype.card α by omega) (fun u hu => (rk u hu).2)
    (by norm_num : (1/2:ℝ)<1) ret
  apply b.trans
  have fR : (F:ℝ)≤(m:ℝ)^2 := by exact_mod_cast hf
  have v0 : (0:ℝ) ≤ ∑ u ∈ C, count (fun τ => pre τ #u=u) := by unfold count; positivity
  calc
    _ ≤ ((m:ℝ)^2/(m:ℝ)^6)*(((Fintype.card α).factorial:ℝ)/(1-(1/2:ℝ))) :=
      mul_le_mul (div_le_div_of_nonneg_right fR (by positivity)) sv v0 (by positivity)
    _ = _ := by change _ = 2/(m:ℝ)^4*_; field_simp; ring

theorem sum (C : Family α) (lab : Finset α → Option α) (name x : Finset α → α)
    (hn : ∀ u ∈ C, lab u=some (name u) ∧ name u ∉ u)
    (hx : ∀ v, #(W C lab v)=1 → W C lab v={x v}) (marks : Finset α → Finset α) {k w L F : ℕ}
    (even : Fintype.card α=2*k) (hm : 1024≤Fintype.card α) (sq : L^2≤Fintype.card α)
    (hw : 16≤w) (hL : 8*w≤L) (rk : ∀ u ∈ C, k≤#u ∧ #u≤k+L)
    (hF : ∀ u ∈ C, #(PoolChain.midExc C lab u)≤F) (hf : F≤(Fintype.card α)^2)
    (ret : Returns C 0 (k+L) (1/2)) {ε : ℝ} (he : 0<ε) :
    (∑ i ∈ Dy k (k+L) w, ∑ t ∈ row k w L i,
      count (fun τ => pre τ t ∈ C ∧ ∃ a ∈ Icc k (A₀ k w i), pre τ a ∈ C)) ≤
      (∑ t ∈ Icc k (k+L), rankFee (Fintype.card α) k t ε*live C t) +
      2/(Fintype.card α:ℝ)^4*((Fintype.card α).factorial:ℝ) +
      (1472/ε)*(135006/(Fintype.card α:ℝ)*((Fintype.card α).factorial:ℝ) +
        8/(w:ℝ)*count (fun τ => GoodPivotCredit.emptyPast C (k+L) (pre τ)) +
        ∑ u ∈ C, count (fun τ => pre τ #u=u)*cleanPrice C name marks L u) := by
  have bd := sum_le_sum (s := Dy k (k+L) w) (fun i hi =>
    sum_le_sum (s := row k w L i) (fun t ht =>
      PaperLongLevel.level C lab name x hn hx even hm sq hw hL rk hF hf ret he hi ht))
  rw [sum_eq (by omega : 1≤w)] at bd
  simp only [sum_add_distrib,mul_assoc,← mul_sum] at bd
  have extend : (∑ t ∈ times k w L, rankFee (Fintype.card α) k t ε*live C t) ≤
      ∑ t ∈ Icc k (k+L), rankFee (Fintype.card α) k t ε*live C t := by
    apply sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc (by omega) le_rfl)
    intro t _ _; unfold rankFee live count; positivity
  exact bd.trans (add_le_add (add_le_add extend (missed C lab name (fun u hu => (hn u hu).1)
    even hm sq hw hL rk hF hf ret)) (mul_le_mul_of_nonneg_left (PaperGapBudget.sum C lab name x hn hx
      marks even hm sq (by omega) hL rk hF hf ret) (by positivity)))

end PaperLongSum
