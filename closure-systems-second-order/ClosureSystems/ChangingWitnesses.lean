import ClosureSystems.StoppedExceptions
import ClosureSystems.PivotPool

/-!
# Charging changing outstanding labels at the first actual eligible pivot

W(C,lab,v) is the project's witness set at pivot v. Fix j≥1 and consider
endpoints that are live and have at least j outstanding labels at their
current pivot. At the first eligible pivot permanently select j of its labels.
Later labels may be different. A live endpoint either contains the selected
points or lies in one of the selected source sites' actual midExc lists.
-/
open Finset ChainModel StoppedDyadCharge StoppedEndpointCover StoppedExceptions
open scoped Classical
namespace ChangingWitnesses
variable {α : Type*} [Fintype α] [DecidableEq α]
abbrev Family (α : Type*) := Finset (Finset α)

noncomputable def labels (C : Family α) (lab : Finset α → Option α) (j : ℕ) (v : Finset α) :
    Finset α :=
  if h : j ≤ #(PivotPool.W C lab v) then (exists_subset_card_eq h).choose else ∅

lemma labels_spec (C : Family α) (lab : Finset α → Option α) (j : ℕ) (v : Finset α)
    (h : j ≤ #(PivotPool.W C lab v)) :
    labels C lab j v ⊆ PivotPool.W C lab v ∧ #(labels C lab j v) = j := by
  simpa [labels, h] using (exists_subset_card_eq h).choose_spec

noncomputable def source (C : Family α) (lab : Finset α → Option α) (v : Finset α) (y : α) :
    Finset α := if h : ∃ p ∈ C, p ⊆ v ∧ lab p = some y then h.choose else ∅

lemma source_spec {C : Family α} {lab : Finset α → Option α} {v : Finset α} {y : α}
    (h : y ∈ PivotPool.W C lab v) :
    source C lab v y ∈ C ∧ source C lab v y ⊆ v ∧ lab (source C lab v y) = some y := by
  have hp := (mem_filter.mp h).2.2
  simpa [source, hp] using hp.choose_spec

noncomputable def keys (C : Family α) (lab : Finset α → Option α) (j : ℕ)
    (pivots : Finset ℕ) : Finset (ℕ × Finset α) :=
  (pivots ×ˢ univ).filter fun i => #i.2 = i.1 ∧ j ≤ #(PivotPool.W C lab i.2)

lemma mem_keys {C : Family α} {lab : Finset α → Option α} {j : ℕ} {pivots : Finset ℕ}
    {i : ℕ × Finset α} : i ∈ keys C lab j pivots ↔
      i.1 ∈ pivots ∧ #i.2 = i.1 ∧ j ≤ #(PivotPool.W C lab i.2) := by simp [keys]

noncomputable def exceptional (C : Family α) (lab : Finset α → Option α) (j : ℕ)
    (v : Finset α) : Family α :=
  (labels C lab j v).biUnion (fun y => PoolChain.midExc C lab (source C lab v y))

lemma exception_card {C : Family α} {lab : Finset α → Option α} {j F : ℕ} {v : Finset α}
    (hj : j ≤ #(PivotPool.W C lab v)) (hF : ∀ p ∈ C, #(PoolChain.midExc C lab p) ≤ F) :
    #(exceptional C lab j v) ≤ j*F := by
  have hs := labels_spec C lab j v hj
  calc
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _y ∈ labels C lab j v, F := sum_le_sum fun y hy => hF _ (source_spec (hs.1 hy)).1
    _ = _ := by simp [hs.2]

lemma require_or_exception {C : Family α} {lab : Finset α → Option α} {j : ℕ}
    {v q : Finset α} (hj : j ≤ #(PivotPool.W C lab v)) (hvq : v ⊆ q) (hq : q ∈ C)
    (gap : #v+2 ≤ #q) :
    v ∪ labels C lab j v ⊆ q ∨ q ∈ exceptional C lab j v := by
  by_cases h : labels C lab j v ⊆ q
  · exact Or.inl (union_subset hvq h)
  obtain ⟨y, hy, hn⟩ := not_subset.mp h
  have src := source_spec ((labels_spec C lab j v hj).1 hy)
  have hslt : source C lab v y ⊂ q := ssubset_of_subset_of_ne (src.2.1.trans hvq)
    (by intro eq; have := card_le_card src.2.1; rw [eq] at this; omega)
  apply Or.inr
  apply mem_biUnion.mpr
  refine ⟨y, hy, ?_⟩
  simp only [PoolChain.midExc, PoolChain.exc, mem_filter]
  exact ⟨⟨hq, hslt, fun x he => by have e : y = x := Option.some.inj (src.2.2.symm.trans he); simpa [← e] using hn⟩,
    by have := card_le_card src.2.1; omega⟩

def Wanted (C : Family α) (lab : Finset α → Option α) (j : ℕ) (G : Path α → Prop)
    (b : ℕ → ℕ) (t : ℕ) (τ : Ordering α) : Prop :=
  G (pre τ) ∧ pre τ t ∈ C ∧ j ≤ #(PivotPool.W C lab (pre τ (b t)))

/-- Finite first-pivot price for the actual W. The first term pays appearances of
all required points. The second pays the union of j source-specific exception
lists with a single binomial tail, summed over every height. -/
theorem price (C : Family α) (lab : Finset α → Option α) (pivots ts : Finset ℕ)
    {e d j H L F : ℕ} (hj : j=e+d) (b z : ℕ → ℕ)
    (G : Path α → Prop) [DecidablePred G] (hG : ∀ a ∈ pivots, Past G a)
    (hH : H ≤ Fintype.card α) (ht : ∀ t ∈ ts, t ≤ H ∧ b t ∈ pivots)
    (gap : ∀ t ∈ ts, b t + max 2 j ≤ t)
    (hz : ∀ a ∈ pivots, ∀ t ∈ Icc (a+j) H, 0 < z t ∧ t-a ≤ 2*z t ∧ z t ≤ L)
    {r M D Wmax : ℝ} (hr : r < 1) (hM : 0 ≤ M) (hD : 0 < D)
    (hret : ∀ a ∈ pivots, Returns C (a+j) H r)
    (hcap : ∀ a ∈ pivots, cap (Fintype.card α) a L e d / (1-r) ≤ M)
    (hweight : 0 ≤ Wmax) (hw : ∀ t ∈ ts, (Fintype.card α : ℝ) / (z t : ℝ)^e ≤ Wmax)
    (hden : ∀ a ∈ pivots, ∀ t ∈ ts, a ≤ b t → D ≤ ((Fintype.card α-a).choose (t-a) : ℝ))
    (hF : ∀ p ∈ C, #(PoolChain.midExc C lab p) ≤ F) :
    ∑ t ∈ ts, (Fintype.card α : ℝ) / (z t : ℝ)^e * count (Wanted C lab j G b t) ≤
      count (fun τ => G (pre τ)) * (M + Wmax * (j*F : ℕ) / D) := by
  let I := keys C lab j pivots
  let S (i : ℕ × Finset α) := i.2 ∪ labels C lab j i.2
  let E (i : ℕ × Finset α) := exceptional C lab j i.2
  let lo (i : ℕ × Finset α) := i.1+j
  have info {i : ℕ × Finset α} (hi : i ∈ I) := mem_keys.mp hi
  have hsize (i : ℕ × Finset α) (hi : i ∈ I) : #(S i) = i.1+(e+d) := by
    have hs := labels_spec C lab j i.2 (info hi).2.2
    have hdis : Disjoint i.2 (labels C lab j i.2) := disjoint_left.mpr
      (fun x hx hy => (mem_filter.mp (hs.1 hy)).2.1 hx)
    dsimp only [S]
    rw [card_union_of_disjoint hdis, (info hi).2.1, hs.2, hj]
  have hgood := endpoint_cover C I S lo ts G (fun i hi => hG i.1 (info hi).1)
    (fun _ _ => subset_union_left) (fun i hi => (info hi).2.1) hsize
    (fun i _ => by dsimp [lo]; omega) hH z
    (fun i hi t h => hz i.1 (info hi).1 t h) hr
    (fun i hi => hret i.1 (info hi).1) hM (fun i hi => hcap i.1 (info hi).1) b
    (fun t h i _ hi => mem_Icc.mpr ⟨by dsimp [lo]; have := gap t h; omega, (ht t h).1⟩)
    (Wanted C lab j G b) (Bad I E G b) (fun t h τ hwant => by
      have hg := gap t h
      have hb := (ht t h).1.trans hH
      refine ⟨hwant.1, hwant.2.1, (b t,pre τ (b t)), ?_, le_rfl, rfl⟩
      exact mem_keys.mpr ⟨(ht t h).2, card_pre τ (by omega), hwant.2.2⟩)
    (fun t h τ hwant hbad i hi hib hpre hfirst => by
      have hg := gap t h
      have htc := card_pre τ ((ht t h).1.trans hH)
      have hx := require_or_exception (info hi).2.2 (hpre ▸ PoolChain.pre_mono τ (by omega))
        hwant.2.1 (by have := (info hi).2.1; omega)
      exact hx.resolve_right (fun he => hbad ⟨i, hi, hib, hpre, ⟨hwant.1, hfirst⟩, he⟩))
  have hbad := first_list I E G (fun i hi => hG i.1 (info hi).1) b ts
    (fun t => (Fintype.card α : ℝ) / (z t : ℝ)^e) hD
    (show (0:ℝ) ≤ (j*F : ℕ) by positivity) hweight (fun t h => ⟨by positivity, hw t h⟩)
    (fun i hi => (info hi).2.1) (fun i hi => by exact_mod_cast exception_card (info hi).2.2 hF)
    (fun i hi t h hib => ⟨by have := gap t h; omega, (ht t h).1.trans hH,
      hden i.1 (info hi).1 t h hib⟩)
  linarith [hgood, hbad]

end ChangingWitnesses
