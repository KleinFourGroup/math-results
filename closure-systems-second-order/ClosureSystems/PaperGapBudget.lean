import ClosureSystems.PaperGapTerms
import ClosureSystems.PaperDyadSum

/-! The sum of all four endpoint terms across the block. The empty-chain
credit remains global, and every unmarked violating site retains its price. -/
open Finset ChainModel StoppedDyadCharge AcquiredPointLift ChangingWitnesses
open PivotPool SingletonCredits PaperVarianceBand PaperDyadSum PaperGapTerms CleanupRequirements
open scoped Classical
namespace PaperGapBudget
variable {α : Type*} [Fintype α] [DecidableEq α]

noncomputable def cleanPrice (C : Family α) (name : Finset α → α)
    (markset : Finset α → Finset α) (L : ℕ) (u : Finset α) :=
  (#(centers name (markset u) u):ℝ)*(cap (Fintype.card α) #u L 2 0/(1-(1/2:ℝ))) +
    ∑ q ∈ plain C name (markset u) u, cap (Fintype.card α) #u L 2 (min 4 #(q\u)-1)/(1-(1/2:ℝ))

theorem sum (C : Family α) (lab : Finset α → Option α) (name x : Finset α → α)
    (hn : ∀ u ∈ C, lab u=some (name u) ∧ name u ∉ u)
    (hx : ∀ v, #(W C lab v)=1 → W C lab v={x v}) (marks : Finset α → Finset α) {k w L F : ℕ}
    (even : Fintype.card α=2*k) (hm : 1024≤Fintype.card α) (hsq : L^2≤Fintype.card α)
    (hw : 4≤w) (hL : 8*w≤L) (ranks : ∀ u ∈ C, k≤#u ∧ #u≤k+L)
    (hF : ∀ u ∈ C, #(PoolChain.midExc C lab u)≤F) (hf : F≤(Fintype.card α)^2)
    (ret : Returns C 0 (k+L) (1/2)) :
    (∑ t ∈ times k w L, (Fintype.card α:ℝ)/(scale k w t:ℝ)^2 * terms C lab x k w L t) ≤
      135006/(Fintype.card α:ℝ)*((Fintype.card α).factorial:ℝ) +
      (8/(w:ℝ))*count (fun τ => GoodPivotCredit.emptyPast C (k+L) (pre τ)) +
      ∑ u ∈ C, count (fun τ => pre τ #u=u)*cleanPrice C name marks L u := by
  let m := Fintype.card α
  let ts := times k w L
  let mass := ((Fintype.card α).factorial:ℝ)
  let f := fun t => (Fintype.card α:ℝ)/(scale k w t:ℝ)^2
  have mp : (0:ℝ)<(m:ℝ) := by dsimp [m]; exact_mod_cast (show 0<Fintype.card α by omega)
  have fp : (0:ℝ) < mass := by unfold mass; exact_mod_cast Nat.factorial_pos _
  have small : 8*L≤Fintype.card α := by nlinarith [Nat.mul_le_mul_right L (show 8≤L by omega)]
  have time (t : ℕ) (ht : t ∈ ts) : pivot k w t≤t ∧ t≤k+L := by
    obtain ⟨a,b⟩ := mem_Icc.mp ht
    have h := (PropVDyadic.kOf_spec (lo := k) (t := t) (by omega : 0<8*w) (by omega : 8*w≤t-k)).1
    change scale k w t≤t-k at h
    unfold pivot; omega
  have witness := (div_le_iff₀ fp).mp (NestedWitnessVariance.paper C lab name hn even hm hw hL hsq ranks ret hF hf)
  have empty := empty_sum C lab x hx even hm hsq hw hL ret
  have clean := SingletonEvents.cleanup_sum C lab name hn marks (fun _ => x)
    (fun t => AveragedGapLevel.good C lab (pivot k w t) (k+L)) (pivot k w) hw hL (by omega)
    (fun u hu => (ranks u hu).1) ts time (by norm_num : (1/2:ℝ)<1) ret
  have cts : (#ts:ℝ)≤(m:ℝ) := by
    have eq : #ts=k+L+1-(k+8*w) := Nat.card_Icc ..
    dsimp [m]; exact_mod_cast (show #ts≤Fintype.card α by omega)
  have bad : (∑ t ∈ ts, f t*(6/(m:ℝ)^3*mass)) ≤ 6/(m:ℝ)*mass := by
    have c : 0≤6/(m:ℝ)^3*mass := by positivity
    have fee (t : ℕ) (h : t ∈ ts) : f t ≤ (m:ℝ) := by
      have bound := (z_bounds hw hL (time t h).2).1
      have one : (1:ℝ)≤(scale k w t:ℝ) := by exact_mod_cast (show 1 ≤ scale k w t by omega)
      exact div_le_self mp.le (one_le_pow₀ one)
    calc
      _ ≤ ∑ t ∈ ts, (m:ℝ)*(6/(m:ℝ)^3*mass) := sum_le_sum fun t h => mul_le_mul_of_nonneg_right (fee t h) c
      _ ≤ (m:ℝ)*((m:ℝ)*(6/(m:ℝ)^3*mass)) := by
        rw [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right cts (mul_nonneg mp.le c)
      _ = _ := by field_simp
  change (∑ t ∈ ts, f t * (count (NestedWitnessVariance.acquiredAt C lab k w t) +
    WitnessVarianceTail.multiMass C lab (fun _ => True) (pivot k w t) t)) ≤ 135000/(m:ℝ)*mass at witness
  simp only [mul_add,sum_add_distrib] at witness
  change (∑ t ∈ ts, f t*total C lab x (pivot k w t) (k+L) t (PsiSplit.hP C (pivot k w t))) ≤ _ at empty
  change (∑ t ∈ ts, f t*total C lab x (pivot k w t) (k+L) t (dirty C lab x (pivot k w t))) ≤
    ∑ u ∈ C, count (fun τ => pre τ #u=u)*cleanPrice C name marks L u at clean
  change (∑ t ∈ ts, f t*terms C lab x k w L t) ≤ 135006/(m:ℝ)*mass + _ + _
  simp only [terms,mul_add,sum_add_distrib]
  dsimp only [m,mass] at bad witness ⊢
  rw [show (135006:ℝ)/(Fintype.card α:ℝ)*((Fintype.card α).factorial:ℝ) =
    135000/(Fintype.card α:ℝ)*((Fintype.card α).factorial:ℝ) +
    6/(Fintype.card α:ℝ)*((Fintype.card α).factorial:ℝ) by ring]
  linarith only [bad,witness,empty,clean]

end PaperGapBudget
