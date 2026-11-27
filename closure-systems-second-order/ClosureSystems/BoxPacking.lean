import Mathlib

/-!
# A finite incidence packing has equal primal and dual certificates

Edges have individual nonnegative capacities. Each budget row puts a nonnegative
bound on the sum of the edges in its specified set. The goal is to maximize total
edge mass. The theorem produces a feasible flow and nonnegative row prices with
the same objective after the individual edge prices are minimized. No invertibility,
positive capacities or nonempty index sets are needed.

Apply Sion's theorem to the compact boxes of flows and prices in [0,2]. A row
over its budget would command price 2. Every edge in it would then have strictly
negative net reward and hence zero flow, contradicting the overload.
-/

open Finset

namespace BoxPacking

variable {I R E : Type*} [Fintype I] [Fintype R] [Fintype E] [DecidableEq E]

private def affine (d : ℝ) (c x : I → ℝ) : ℝ := d + ∑ i, x i * c i

private lemma affine_mix (d : ℝ) (c x y : I → ℝ) (r s : ℝ) (hrs : r + s = 1) :
    affine d c (r • x + s • y) = r • affine d c x + s • affine d c y := by
  have h : ∑ i, (r * x i + s * y i) * c i =
      r * (∑ i, x i * c i) + s * (∑ i, y i * c i) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  simp only [affine, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h]
  nlinarith [congrArg (fun a : ℝ => a * d) hrs]

private lemma affine_convex (d : ℝ) (c : I → ℝ) {T : Set (I → ℝ)} (ht : Convex ℝ T) :
    ConvexOn ℝ T (affine d c) :=
  ⟨ht, fun x _ y _ r s _ _ hrs => (affine_mix d c x y r s hrs).le⟩

private lemma affine_concave (d : ℝ) (c : I → ℝ) {T : Set (I → ℝ)} (ht : Convex ℝ T) :
    ConcaveOn ℝ T (affine d c) :=
  ⟨ht, fun x _ y _ r s _ _ hrs => (affine_mix d c x y r s hrs).ge⟩

/-- A box maximizer saturates positive coefficients and vanishes on negative ones. -/
private lemma best_coordinate (c U x : I → ℝ) (hx : x ∈ Set.Icc 0 U)
    (hmax : ∀ y ∈ Set.Icc 0 U, (∑ i, y i * c i) ≤ ∑ i, x i * c i) (j : I) :
    (0 < c j → x j = U j) ∧ (c j < 0 → x j = 0) := by
  classical
  have change_one (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ U j) : (r - x j) * c j ≤ 0 := by
    let y i := if i = j then r else x i
    have hy : y ∈ Set.Icc 0 U := by
      constructor <;> intro i <;> by_cases hi : i = j
      · simpa [y, hi] using hr
      · simpa [y, hi] using hx.1 i
      · simpa [y, hi] using hr'
      · simpa [y, hi] using hx.2 i
    have he : (∑ i, y i * c i) = (∑ i, x i * c i) + (r - x j) * c j := by
      calc
        _ = ∑ i, (x i * c i + if i = j then (r - x j) * c j else 0) := by
          apply sum_congr rfl
          intro i _
          by_cases hi : i = j
          · simp [y, hi]; ring
          · simp [y, hi]
        _ = _ := by simp [sum_add_distrib]
    have h := hmax y hy
    linarith
  constructor
  · intro h
    have hh := change_one (U j) ((hx.1 j).trans (hx.2 j)) le_rfl
    exact le_antisymm (hx.2 j) (by nlinarith)
  · intro h
    have hh := change_one 0 le_rfl ((hx.1 j).trans (hx.2 j))
    exact le_antisymm (by nlinarith) (hx.1 j)

private def incidence (rows : R → Finset E) (i : R) (e : E) : ℝ :=
  if e ∈ rows i then 1 else 0

def load (rows : R → Finset E) (w : E → ℝ) (i : R) : ℝ :=
  ∑ e, incidence rows i e * w e

def edgePrice (rows : R → Finset E) (p : R → ℝ) (e : E) : ℝ :=
  ∑ i, p i * incidence rows i e

omit [Fintype R] in
theorem load_eq_sum (rows : R → Finset E) (w : E → ℝ) (i : R) :
    load rows w i = ∑ e ∈ rows i, w e := by
  simp [load, incidence, ite_mul]

omit [Fintype E] in
theorem edgePrice_eq_sum (rows : R → Finset E) (p : R → ℝ) (e : E) :
    edgePrice rows p e = ∑ i ∈ univ.filter (fun i => e ∈ rows i), p i := by
  simp [edgePrice, incidence, mul_ite, sum_filter]

private def payoff (rows : R → Finset E) (b p : R → ℝ) (w : E → ℝ) : ℝ :=
  affine (∑ e, w e) (fun i => b i - load rows w i) p

private lemma payoff_edge (rows : R → Finset E) (b p : R → ℝ) (w : E → ℝ) :
    payoff rows b p w = affine (∑ i, p i * b i) (fun e => 1 - edgePrice rows p e) w := by
  have adj : (∑ i, p i * load rows w i) = ∑ e, w e * edgePrice rows p e := by
    simp only [load, edgePrice, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun e _ => sum_congr rfl fun i _ => by ring
  simp only [payoff, affine, mul_sub, sum_sub_distrib, mul_one, adj]
  ring

private lemma saddle (rows : R → Finset E) (b : R → ℝ) (cap : E → ℝ) (hc : ∀ e, 0 ≤ cap e) :
    ∃ p ∈ Set.Icc 0 (fun _ : R => (2 : ℝ)), ∃ w ∈ Set.Icc 0 cap,
      IsSaddlePointOn (Set.Icc 0 (fun _ : R => (2 : ℝ))) (Set.Icc 0 cap)
        (payoff rows b) p w := by
  let X := Set.Icc (0 : R → ℝ) (fun _ => 2)
  let Y := Set.Icc (0 : E → ℝ) cap
  have neX : X.Nonempty := ⟨0, le_rfl, fun _ => by norm_num⟩
  have neY : Y.Nonempty := ⟨0, le_rfl, hc⟩
  have cx : Convex ℝ X := convex_Icc _ _
  have cy : Convex ℝ Y := convex_Icc _ _
  apply Sion.exists_isSaddlePointOn neX cx isCompact_Icc _ _ cy neY isCompact_Icc
  · intro p _
    have cont : Continuous (payoff rows b p) := by
      simp_rw [show payoff rows b p = affine (∑ i, p i * b i) (fun e => 1 - edgePrice rows p e)
        from funext (payoff_edge rows b p)]
      unfold affine
      fun_prop
    exact cont.continuousOn.upperSemicontinuousOn
  · intro p _
    change QuasiconcaveOn ℝ Y (payoff rows b p)
    rw [show payoff rows b p = _ from funext (payoff_edge rows b p)]
    exact (affine_concave _ _ cy).quasiconcaveOn
  · intro w _
    have cont : Continuous (fun p => payoff rows b p w) := by unfold payoff affine; fun_prop
    exact cont.continuousOn.lowerSemicontinuousOn
  · intro w _
    exact (affine_convex _ _ cx).quasiconvexOn

/-- Exact primal and dual certificates for a finite 0-1 packing with individual edge caps. -/
theorem certificates (rows : R → Finset E) (b : R → ℝ) (cap : E → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hc : ∀ e, 0 ≤ cap e) :
    ∃ w ∈ Set.Icc 0 cap, ∃ p ∈ Set.Icc 0 (fun _ : R => (2 : ℝ)),
      (∀ i, load rows w i ≤ b i) ∧
      (∑ e, w e) = (∑ i, p i * b i) + ∑ e, cap e * max (1 - edgePrice rows p e) 0 := by
  obtain ⟨p, hp, w, hw, h⟩ := saddle rows b cap hc
  have hrow (i : R) : (0 < load rows w i - b i → p i = 2) ∧
      (load rows w i - b i < 0 → p i = 0) := by
    apply best_coordinate _ _ _ hp _ i
    intro q hq
    have hs := h q hq w hw
    simp only [payoff, affine, mul_sub, sum_sub_distrib] at hs ⊢
    linarith
  have hedge (e : E) : (0 < 1 - edgePrice rows p e → w e = cap e) ∧
      (1 - edgePrice rows p e < 0 → w e = 0) := by
    apply best_coordinate _ _ _ hw _ e
    intro v hv
    have hs := h p hp v hv
    rw [payoff_edge, payoff_edge] at hs
    exact (add_le_add_iff_left _).mp hs
  have feasible (i : R) : load rows w i ≤ b i := by
    by_contra! hover
    have hi := (hrow i).1 (by linarith)
    have hzero : load rows w i = 0 := by
      apply sum_eq_zero
      intro e _
      by_cases he : e ∈ rows i
      · have hnon (j : R) : 0 ≤ p j * incidence rows j e :=
          mul_nonneg (hp.1 j) (by unfold incidence; split <;> norm_num)
        have hcost : 2 ≤ edgePrice rows p e := by
          have hle := single_le_sum (fun j (_ : j ∈ (univ : Finset R)) => hnon j) (mem_univ i)
          simpa [edgePrice, incidence, hi, he] using hle
        rw [(hedge e).2 (by linarith), mul_zero]
      · simp [incidence, he]
    linarith [hb i]
  have hslack (i : R) : p i * (b i - load rows w i) = 0 := by
    rcases (feasible i).lt_or_eq with hlt | heq
    · rw [(hrow i).2 (by linarith), zero_mul]
    · rw [heq, sub_self, mul_zero]
  have hnet (e : E) : w e * (1 - edgePrice rows p e) =
      cap e * max (1 - edgePrice rows p e) 0 := by
    rcases lt_trichotomy (1 - edgePrice rows p e) 0 with hlt | heq | hgt
    · rw [(hedge e).2 hlt, zero_mul, max_eq_right hlt.le, mul_zero]
    · rw [heq, max_self, mul_zero, mul_zero]
    · rw [(hedge e).1 hgt, max_eq_left hgt.le]
  refine ⟨w, hw, p, hp, feasible, ?_⟩
  have he := payoff_edge rows b p w
  simpa only [payoff, affine, hslack, sum_const_zero, add_zero, hnet] using he

end BoxPacking

