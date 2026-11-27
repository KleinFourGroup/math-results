import ClosureSystems.WeightedRowReveal
import ClosureSystems.ForcedFibres

/-!
# Weighted row entropy for a finite law of filled sites

The row consists of actual Boolean observations on a finite sample space with
arbitrary nonnegative masses. Its recursive entropy charges are homogeneous, so
this applies also after fixing a prefix of an earlier row, including a null prefix.
A compatible outcome has a common point among its positive-flow neighbors.
Learn that point, or a special symbol for incompatibility. The point restricts
the possibly selected neighbors to its star. On incompatibility pay the outflow.
-/

open Finset Real WeightedRowReveal SplitEntropy
namespace FarStarEntropy

variable {ι Ω σ : Type*} [Fintype Ω]

def part (x : Ω → Bool) (b : Bool) (m : Ω → ℝ) (a : Ω) : ℝ :=
  if x a = b then m a else 0

noncomputable def atSymbol [DecidableEq σ] (v : Ω → σ) (m : Ω → ℝ) (s : σ) :=
  ∑ a, if v a = s then m a else 0

noncomputable def tree [DecidableEq σ] (x : ι → Ω → Bool) (v : Ω → σ) :
    (is : List ι) → (Ω → ℝ) → Row ι σ is
  | [], m => .leaf (atSymbol v m)
  | i :: is, m => .step i (tree x v is (part (x i) false m))
                          (tree x v is (part (x i) true m))

omit [Fintype Ω] in
lemma part_nonneg (x : Ω → Bool) (b) {m : Ω → ℝ} (hm : ∀ a, 0 ≤ m a) :
    ∀ a, 0 ≤ part x b m a := by
  intro a
  unfold part
  split <;> simp [hm a]

lemma vector_tree [DecidableEq σ] (x : ι → Ω → Bool) (v : Ω → σ)
    (is : List ι) (m : Ω → ℝ) : vector (tree x v is m) = atSymbol v m := by
  induction is generalizing m with
  | nil => rfl
  | cons i rest ih =>
    ext s
    simp only [tree, vector, Pi.add_apply, ih, atSymbol, ← sum_add_distrib]
    apply sum_congr rfl
    intro a _
    cases h : x i a <;> by_cases e : v a = s <;> simp [part, e, h]

lemma mass_symbol [Fintype σ] [DecidableEq σ] (v : Ω → σ) (m : Ω → ℝ) :
    mass (atSymbol v m) = mass m := by
  unfold mass atSymbol
  rw [sum_comm]
  simp

lemma valid_tree [DecidableEq σ] (x : ι → Ω → Bool) (v : Ω → σ)
    (is : List ι) (m : Ω → ℝ) (hm : ∀ a, 0 ≤ m a) : Valid (tree x v is m) := by
  induction is generalizing m with
  | nil =>
    intro _
    exact sum_nonneg fun _ _ => by split <;> simp_all
  | cons i rest ih =>
    exact ⟨ih _ (part_nonneg _ _ hm), ih _ (part_nonneg _ _ hm)⟩

lemma allowed_tree [DecidableEq σ] (x : ι → Ω → Bool) (v : Ω → σ)
    (ok : ι → σ → Bool) (is : List ι) (m : Ω → ℝ)
    (h : ∀ i ∈ is, ∀ a, m a ≠ 0 → x i a = true → ok i (v a) = true) :
    Allowed ok (tree x v is m) := by
  induction is generalizing m with
  | nil => trivial
  | cons i rest ih =>
    refine ⟨?_, ?_, ?_⟩
    · intro s hs
      rw [vector_tree]
      apply sum_eq_zero
      intro a _
      by_cases em : m a = 0
      · simp [part, em]
      by_cases ev : v a = s
      · cases hx : x i a with
        | false => simp [part, hx]
        | true =>
          have hit := h i (by simp) a em hx
          rw [ev, hs] at hit
          contradiction
      · simp [ev]
    all_goals
      apply ih
      intro j hj a ha hx
      apply h j (List.mem_cons_of_mem _ hj) a _ hx
      intro e
      simp [part, e] at ha

/-- Sum in nats of the individual weighted conditional entropies in the stated order.
The mass of a branch is the mass on the original outcomes restricted by its prefix. -/
noncomputable def ordered (x : ι → Ω → Bool) (w : ι → ℝ) :
    List ι → (Ω → ℝ) → ℝ
  | [], _ => 0
  | i :: is, m =>
    w i * bit (mass (part (x i) false m)) (mass (part (x i) true m)) +
    ordered x w is (part (x i) false m) + ordered x w is (part (x i) true m)

theorem charge_tree [Fintype σ] [DecidableEq σ] (x : ι → Ω → Bool) (v : Ω → σ)
    (w : ι → ℝ) (is : List ι) (m : Ω → ℝ) :
    charge w (tree x v is m) = ordered x w is m := by
  induction is generalizing m with
  | nil => rfl
  | cons i rest ih => simp [tree, charge, ordered, vector_tree, mass_symbol, ih]

/-- The symbol is free to be any deterministic function of the entire outcome.
On a common-point symbol the remaining entropy costs at most the star budget times
the compatible mass. With the exceptional symbol it costs the larger row budget. -/
theorem far_row {Y : Type*} [Fintype Y] [DecidableEq Y] (x : ι → Ω → Bool)
    (v : Ω → Option Y) (ok : ι → Option Y → Bool) (w : ι → ℝ) (is : List ι)
    (m : Ω → ℝ) (hm : ∀ a, 0 ≤ m a) {B star out : ℝ}
    (hB : 0 ≤ B) (hw : ∀ i, 0 ≤ w i) (hmax : ∀ i, w i ≤ B)
    (h : ∀ i ∈ is, ∀ a, m a ≠ 0 → x i a = true → ok i (v a) = true)
    (hstar : ∀ y, permitted w ok is (some y) ≤ star)
    (hout : permitted w ok is none ≤ out) :
    ordered x w is m / log 2 ≤ B * mass m * logb 2 (Fintype.card Y + 1) +
      atSymbol v m none * out + (mass m - atSymbol v m none) * star := by
  have hp (s : Option Y) : 0 ≤ atSymbol v m s :=
    sum_nonneg fun _ _ => by split <;> simp_all
  have hh := weighted_reveal w hB hw hmax ok (tree x v is m)
    (valid_tree x v is m hm) (allowed_tree x v ok is m h)
  rw [charge_tree, vector_tree, mass_symbol, Fintype.card_option, Nat.cast_add,
    Nat.cast_one, Fintype.sum_option] at hh
  have htotal := mass_symbol v m
  unfold mass at htotal
  rw [Fintype.sum_option] at htotal
  have hs := sum_le_sum (fun y (_ : y ∈ (univ : Finset Y)) =>
    mul_le_mul_of_nonneg_left (hstar y) (hp (some y)))
  rw [← sum_mul] at hs
  have heq : (∑ y, atSymbol v m (some y)) = mass m - atSymbol v m none := by
    unfold mass
    linarith
  rw [heq] at hs
  linarith [mul_le_mul_of_nonneg_left hout (hp none)]

section Filled
open ForcedFibres BlockIndependent

variable {α : Type*} [Fintype α] [DecidableEq α]

def Common (T : Family α) (u : Finset α) (w : Finset α → ℝ) (row : List (Finset α))
    (y : α) : Prop := y ∉ u ∧ ∀ q ∈ row, w q ≠ 0 → q ∈ T → y ∈ q

noncomputable def label (u : Finset α) (w : Finset α → ℝ) (row : List (Finset α))
    (T : Family α) : Option α := by
  classical
  exact if h : ∃ y, Common T u w row y then some h.choose else none

noncomputable def starOK (u : Finset α) (w : Finset α → ℝ) (q : Finset α) : Option α → Bool
  | none => true
  | some y => decide (y ∉ u) && (if w q = 0 then true else decide (y ∈ q))

lemma label_support (u : Finset α) (w : Finset α → ℝ) (row : List (Finset α))
    {q : Finset α} (hq : q ∈ row) {T : Family α} (hT : q ∈ T) :
    starOK u w q (label u w row T) = true := by
  classical
  unfold label
  split
  next h =>
    by_cases hw : w q = 0
    · simp [starOK, hw, h.choose_spec.1]
    · simp [starOK, hw, h.choose_spec.1, h.choose_spec.2 q hq hw hT]
  next => rfl

/-- Incompatible selected upper sites strictly force a site in the original recovered
generator, even if the incompatible collection used newly filled members. -/
theorem forced_of_label_none (u : Finset α) (w : Finset α → ℝ) (row : List (Finset α))
    (outside : ∃ y, y ∉ u) (upper : ∀ q ∈ row, w q ≠ 0 → u ⊂ q)
    {C T : Family α} (hTC : T ⊆ C) (hn : label u w row T = none) :
    ForcedAt (irr T) u := by
  classical
  have hno : ¬ ∃ y, Common T u w row y := by
    simpa [label] using hn
  have miss (y : α) (hy : y ∉ u) : ∃ q ∈ row, w q ≠ 0 ∧ q ∈ T ∧ y ∉ q := by
    by_contra! h
    exact hno ⟨y, hy, fun q hq hw ht => h q hq hw ht⟩
  apply (forced_fill_iff (irr_subset T) (subset_generators_union_forced hTC) u).mp
  obtain ⟨y, hy⟩ := outside
  obtain ⟨q, hq, hw, hqt, _⟩ := miss y hy
  refine ⟨⟨q, mem_filter.mpr ⟨hqt, upper q hq hw⟩⟩, ?_⟩
  apply Subset.antisymm _ (subset_inf_of_forall fun r hr => (mem_filter.mp hr).2.1)
  intro z hz
  by_contra hzu
  obtain ⟨r, hr, hwr, hrt, hzr⟩ := miss z hzu
  have har : r ∈ above T u := mem_filter.mpr ⟨hrt, upper r hr hwr⟩
  exact hzr (inf_subset_of_mem har hz)

/-- Distant-incidence estimate on the original ordered row of actual filled families.
Sites with zero incident flow are permitted in the row. The exceptional probability
is paid at the recovered generator's forced site. The masses can be conditional. -/
theorem filled_far_row (u : Finset α) (w : Finset α → ℝ) (row : List (Finset α))
    (C : Family α) (m : Family α → ℝ) (hm : ∀ T, 0 ≤ m T)
    (support : ∀ T, m T ≠ 0 → T ⊆ C) (outside : ∃ y, y ∉ u)
    (upper : ∀ q ∈ row, w q ≠ 0 → u ⊂ q)
    {B star out : ℝ} (hB : 0 ≤ B) (hstar0 : 0 ≤ star) (hout0 : 0 ≤ out)
    (hw : ∀ q, 0 ≤ w q) (hmax : ∀ q, w q ≤ B)
    (hstar : ∀ y ∉ u, permitted w (starOK u w) row (some y) ≤ star)
    (hout : permitted w (starOK u w) row none ≤ out) :
    ordered (fun q T => decide (q ∈ T)) w row m / log 2 ≤
      B * mass m * logb 2 (Fintype.card α + 1) + mass m * star +
        (∑ T, if ForcedAt (irr T) u then m T else 0) * out := by
  classical
  let v := label u w row
  have hs (y : α) : permitted w (starOK u w) row (some y) ≤ star := by
    by_cases hy : y ∈ u
    · have hz (js : List (Finset α)) : permitted w (starOK u w) js (some y) = 0 := by
        induction js with
        | nil => rfl
        | cons q js ih => simp [permitted, starOK, hy, ih]
      simpa [hz] using hstar0
    · exact hstar y hy
  have h := far_row (fun q T => decide (q ∈ T)) v (starOK u w) w row m hm hB hw hmax
    (fun _ hq _ _ hit => label_support u w row hq (of_decide_eq_true hit)) hs hout
  have h0 : 0 ≤ atSymbol v m none := sum_nonneg fun _ _ => by split <;> simp_all
  have h1 : atSymbol v m none ≤ ∑ T, if ForcedAt (irr T) u then m T else 0 := by
    apply sum_le_sum
    intro T _
    by_cases ha : m T = 0
    · simp [ha]
    by_cases he : v T = none
    · simp [he, forced_of_label_none u w row outside upper (support T ha) he]
    · simp [he]; split <;> simp [hm T]
  linarith [mul_le_mul_of_nonneg_right h1 hout0, mul_nonneg h0 hstar0]

end Filled

end FarStarEntropy

