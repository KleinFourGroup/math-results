import ClosureSystems.BoxPacking
import ClosureSystems.ThresholdRounding

/-!
# The finite flow comparison used by Conjecture Θ

Every edge has individual capacity, every site has separately one unit of incoming and
one unit of outgoing capacity, and each source-star has a prescribed capacity. Edges
carry at most three such stars, all at their own tail. If the integral score bound holds
for every vertex subset and star deletion, a single feasible flow on the whole graph
achieves enough rebate. Both the primal witness and the comparison bound are conclusions;
LP duality is proved in BoxPacking. Empty types and zero capacities are allowed.
-/

open Finset ThresholdRounding
namespace FlowComparison

variable {V S E : Type*} [Fintype V] [Fintype S] [Fintype E]
    [DecidableEq V] [DecidableEq S] [DecidableEq E]

theorem exists_flow (tail head : E → V) (stars : E → Finset S) (owner : S → V)
    (arity : ∀ e, #(stars e) ≤ 3) (atTail : ∀ e s, s ∈ stars e → owner s = tail e)
    (cap : E → ℝ) (starCap : S → ℝ) (hc : ∀ e, 0 ≤ cap e) (hs : ∀ s, 0 ≤ starCap s)
    (K : ℝ) (hpool : ∀ R : Finset V, ∀ Z : Finset S,
      (#R : ℝ) - (∑ s ∈ Z, starCap s / 3) -
        (∑ e ∈ surviving tail head stars R Z, cap e) ≤ K) :
    ∃ w ∈ Set.Icc 0 cap,
      (∀ v, (∑ e ∈ univ.filter (fun e => tail e = v), w e) ≤ 1) ∧
      (∀ v, (∑ e ∈ univ.filter (fun e => head e = v), w e) ≤ 1) ∧
      (∀ s, (∑ e ∈ univ.filter (fun e => s ∈ stars e), w e) ≤ starCap s) ∧
      (Fintype.card V : ℝ) - (∑ e, w e) ≤ K := by
  classical
  let rows : (V ⊕ V) ⊕ S → Finset E := Sum.elim
    (Sum.elim (fun v => univ.filter (fun e => tail e = v))
      (fun v => univ.filter (fun e => head e = v)))
    (fun s => univ.filter (fun e => s ∈ stars e))
  let budget : (V ⊕ V) ⊕ S → ℝ := Sum.elim (fun _ => 1) starCap
  have hb : ∀ i, 0 ≤ budget i := by
    rintro (v | s)
    · exact zero_le_one
    · exact hs s
  obtain ⟨w, hw, p, hp, feasible, equal⟩ := BoxPacking.certificates rows budget cap hb hc
  simp_rw [BoxPacking.load_eq_sum] at feasible
  refine ⟨w, hw, fun v => feasible (.inl (.inl v)), fun v => feasible (.inl (.inr v)),
    fun s => feasible (.inr s), ?_⟩
  let a (v : V) := p (.inl (.inl v))
  let b (v : V) := p (.inl (.inr v))
  let q (s : S) := p (.inr s)
  have edge (e : E) : BoxPacking.edgePrice rows p e =
      a (tail e) + b (head e) + ∑ s ∈ stars e, q s := by
    rw [BoxPacking.edgePrice_eq_sum]
    simp [rows, a, b, q, sum_filter, Fintype.sum_sum_type]
  have hbudget : (∑ i, p i * budget i) =
      (∑ v, a v) + (∑ v, b v) + ∑ s, q s * starCap s := by
    simp [budget, a, b, q, Fintype.sum_sum_type]
  have hbkt (e : E) : cap e * max (1 - BoxPacking.edgePrice rows p e) 0 =
      max (1 - a (tail e) - b (head e) - ∑ s ∈ stars e, q s) 0 * cap e := by
    rw [edge, mul_comm]
    congr 2
    ring
  have hdisc (s : S) : 3 * q s * (starCap s / 3) = q s * starCap s := by ring
  have hr := round_prices tail head stars owner arity atTail a b q
    (fun s => starCap s / 3) cap (fun v => hp.1 _) (fun v => hp.1 _)
    (fun s => hp.1 _) (fun s => div_nonneg (hs s) (by norm_num)) hc K hpool
  simp only [hbudget, hbkt] at equal
  simpa only [equal, hdisc] using hr

end FlowComparison

