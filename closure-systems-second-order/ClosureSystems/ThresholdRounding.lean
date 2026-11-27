import Mathlib

/-!
# Shared-threshold rounding of tail, head and point-star prices

Plain reading. Every site has separate tail and head prices. Every edge has one tail,
one head, and at most three indexed stars belonging to its tail (possibly none).
Assume every integral comparison pool, with arbitrary discarded stars, satisfies a
given score bound. Then the same bound holds for the original pool minus the cost
of any nonnegative dual-price assignment. The star coefficient in the dual is three
times its per-discard cost. This implication is independent of an LP solver.
-/

open Finset MeasureTheory

namespace ThresholdRounding

structure Ticket where
  lo : ℝ
  hi : ℝ
  price : ℝ

noncomputable def Ticket.atPoint (p : Ticket) (t : ℝ) : ℝ :=
  (Set.Icc p.lo p.hi).indicator (fun _ => p.price) t

def Ticket.budget (p : Ticket) : ℝ := max (p.hi - p.lo) 0 * p.price

private theorem ticket_on (p : Ticket) (t : ℝ) (ht : p.lo ≤ t ∧ t ≤ p.hi) :
    p.atPoint t = p.price :=
  Set.indicator_of_mem (s := Set.Icc p.lo p.hi) ht _

private theorem integrable_ticket (p : Ticket) :
    IntegrableOn p.atPoint (Set.Icc 0 1) := by
  have hc : IntegrableOn (fun _ : ℝ => p.price) (Set.Icc 0 1) :=
    integrableOn_const measure_Icc_lt_top.ne
  exact hc.indicator measurableSet_Icc

private theorem ticket_integral_le (p : Ticket) (hp : 0 ≤ p.price) :
    (∫ t in Set.Icc (0 : ℝ) 1, p.atPoint t) ≤ p.budget := by
  change (∫ t in Set.Icc (0 : ℝ) 1, (Set.Icc p.lo p.hi).indicator
    (fun _ : ℝ => p.price) t) ≤ _
  rw [setIntegral_indicator measurableSet_Icc, Set.Icc_inter_Icc,
    setIntegral_const, Real.volume_real_Icc, smul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hp
  exact max_le_max_right _ (sub_le_sub (min_le_right _ _) (le_max_right _ _))

/-- Finite weighted interval cover. Clipping at the endpoints can only reduce a budget. -/
theorem cover_bound {ι : Type*} [Fintype ι] (P : ι → Ticket) (q : ℝ)
    (hpos : ∀ i, 0 ≤ (P i).price)
    (hcover : ∀ t ∈ Set.Icc (0 : ℝ) 1, q ≤ ∑ i, (P i).atPoint t) :
    q ≤ ∑ i, (P i).budget := by
  have hc : IntegrableOn (fun _ : ℝ => q) (Set.Icc 0 1) :=
    integrableOn_const measure_Icc_lt_top.ne
  have hi (i : ι) := integrable_ticket (P i)
  calc
    q = ∫ _t in Set.Icc (0 : ℝ) 1, q := by
      rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num), smul_eq_mul]
      ring
    _ ≤ ∫ t in Set.Icc (0 : ℝ) 1, ∑ i, (P i).atPoint t :=
      setIntegral_mono_on hc (integrable_finsetSum _ (fun i _ => hi i))
        measurableSet_Icc hcover
    _ = ∑ i, ∫ t in Set.Icc (0 : ℝ) 1, (P i).atPoint t :=
      integral_finsetSum _ (fun i _ => hi i)
    _ ≤ _ := sum_le_sum fun i _ => ticket_integral_le (P i) (hpos i)

variable {V S E : Type*} [Fintype V] [Fintype S] [Fintype E]
    [DecidableEq V] [DecidableEq S]

def surviving (tail head : E → V) (stars : E → Finset S) (R : Finset V) (Z : Finset S) :
    Finset E := univ.filter (fun e => tail e ∈ R ∧ head e ∈ R ∧ Disjoint (stars e) Z)

/-- Integral penalties imply the full dual-price estimate, including sites in both roles. -/
theorem round_prices (tail head : E → V) (stars : E → Finset S) (owner : S → V)
    (arity : ∀ e, #(stars e) ≤ 3) (atTail : ∀ e s, s ∈ stars e → owner s = tail e)
    (a b : V → ℝ) (sprice discard : S → ℝ) (cap : E → ℝ)
    (ha : ∀ v, 0 ≤ a v) (hb : ∀ v, 0 ≤ b v) (hs : ∀ s, 0 ≤ sprice s)
    (hd : ∀ s, 0 ≤ discard s) (hc : ∀ e, 0 ≤ cap e) (K : ℝ)
    (hpool : ∀ R : Finset V, ∀ Z : Finset S,
      (#R : ℝ) - (∑ s ∈ Z, discard s) -
        (∑ e ∈ surviving tail head stars R Z, cap e) ≤ K) :
    (Fintype.card V : ℝ) - ((∑ v, a v) + (∑ v, b v) +
      (∑ s, 3 * sprice s * discard s) +
      (∑ e, max (1 - a (tail e) - b (head e) - ∑ s ∈ stars e, sprice s) 0 * cap e)) ≤ K := by
  classical
  let A (v : V) : Ticket := ⟨0, a v, 1⟩
  let B (v : V) : Ticket := ⟨1 - b v, 1, 1⟩
  let D (s : S) : Ticket := ⟨a (owner s), a (owner s) + 3 * sprice s, discard s⟩
  let X (e : E) : Ticket :=
    ⟨a (tail e) + ∑ s ∈ stars e, sprice s, 1 - b (head e), cap e⟩
  let P : ((V ⊕ V) ⊕ S) ⊕ E → Ticket := Sum.elim (Sum.elim (Sum.elim A B) D) X
  have hp : ∀ i, 0 ≤ (P i).price := by
    rintro (((v | v) | s) | e)
    · exact zero_le_one
    · exact zero_le_one
    · exact hd s
    · exact hc e
  have point_nonneg (p : Ticket) (h : 0 ≤ p.price) (t : ℝ) : 0 ≤ p.atPoint t :=
    Set.indicator_nonneg (fun _ _ => h) _
  have hh := cover_bound P ((Fintype.card V : ℝ) - K) hp
  have cover : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (Fintype.card V : ℝ) - K ≤ ∑ i, (P i).atPoint t := by
    intro t ht
    let R := univ.filter (fun v : V => a v < t ∧ t ≤ 1 - b v)
    let Z := univ.filter (fun s : S => a (owner s) < t ∧ t ≤ a (owner s) + 3 * sprice s)
    have hr (v : V) : v ∈ R ↔ a v < t ∧ t ≤ 1 - b v := by simp [R]
    have hz (s : S) : s ∈ Z ↔ a (owner s) < t ∧ t ≤ a (owner s) + 3 * sprice s := by simp [Z]
    have site (v : V) : (1 : ℝ) ≤ (if v ∈ R then 1 else 0) +
        (A v).atPoint t + (B v).atPoint t := by
      have hA := point_nonneg (A v) zero_le_one t
      have hB := point_nonneg (B v) zero_le_one t
      by_cases h : v ∈ R
      · simp only [ite_eq_left h]; linarith
      · simp only [ite_eq_right h, zero_add]
        by_cases hleft : a v < t
        · have hright : 1 - b v < t := lt_of_not_ge (fun h' => h ((hr v).mpr ⟨hleft,h'⟩))
          have he : (B v).atPoint t = 1 :=
            ticket_on (B v) t ⟨hright.le, ht.2⟩
          linarith
        · have he : (A v).atPoint t = 1 :=
            ticket_on (A v) t ⟨ht.1, le_of_not_gt hleft⟩
          linarith
    have hsites := sum_le_sum (s := (univ : Finset V)) (fun v _ => site v)
    simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one,
      sum_boole, filter_mem_eq_inter, univ_inter] at hsites
    have hstars : (∑ s ∈ Z, discard s) ≤ ∑ s, (D s).atPoint t := by
      calc
        _ = ∑ s ∈ Z, (D s).atPoint t := by
          apply sum_congr rfl
          intro s h
          exact (ticket_on (D s) t ⟨((hz s).mp h).1.le, ((hz s).mp h).2⟩).symm
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun s _ _ => point_nonneg _ (hd s) _)
    have hedges : (∑ e ∈ surviving tail head stars R Z, cap e) ≤ ∑ e, (X e).atPoint t := by
      calc
        _ = ∑ e ∈ surviving tail head stars R Z, (X e).atPoint t := by
          apply sum_congr rfl
          intro e he
          obtain ⟨hle, hhi, hdis⟩ := (mem_filter.mp he).2
          have ht' := ((hr _).mp hle).1
          have hmax (s) (hse : s ∈ stars e) : sprice s ≤ (t - a (tail e)) / 3 := by
            have hnot := Finset.disjoint_left.mp hdis hse
            have hnot' : ¬ t ≤ a (tail e) + 3 * sprice s := by
              intro hup
              apply hnot
              rw [hz, atTail e s hse]
              exact ⟨ht', hup⟩
            linarith
          have hsum := sum_le_sum (fun s hse => hmax s hse)
          rw [sum_const, nsmul_eq_mul] at hsum
          have hcard : (#(stars e) : ℝ) ≤ 3 := by exact_mod_cast arity e
          have hbound := mul_le_mul_of_nonneg_right hcard (by linarith : 0 ≤ (t - a (tail e))/3)
          have hlo : a (tail e) + (∑ s ∈ stars e, sprice s) ≤ t := by linarith
          exact (ticket_on (X e) t ⟨hlo, ((hr _).mp hhi).2⟩).symm
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun e _ _ => point_nonneg _ (hc e) _)
    simp only [P, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    linarith [hpool R Z]
  have bound := hh cover
  have ba (v : V) : (A v).budget = a v := by simp [A, Ticket.budget, ha]
  have bb (v : V) : (B v).budget = b v := by simp [B, Ticket.budget, hb]
  have bd (s : S) : (D s).budget = 3 * sprice s * discard s := by
    have hn : 0 ≤ 3 * sprice s := mul_nonneg (by norm_num) (hs s)
    simp [D, Ticket.budget, hn]
  have bx (e : E) : (X e).budget =
      max (1 - a (tail e) - b (head e) - ∑ s ∈ stars e, sprice s) 0 * cap e := by
    have heq : 1 - b (head e) - (a (tail e) + ∑ s ∈ stars e, sprice s) =
        1 - a (tail e) - b (head e) - ∑ s ∈ stars e, sprice s := by ring
    simp only [X, Ticket.budget, heq]
  simp only [P, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ba, bb, bd, bx] at bound
  linarith

end ThresholdRounding

