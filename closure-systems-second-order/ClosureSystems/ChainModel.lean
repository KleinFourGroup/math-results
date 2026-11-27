import Mathlib

/-!
# A finite model of uniform maximal chains (notes/one_log_blueprint.md, Section 2)

A uniform maximal chain of the Boolean lattice on a Fintype `α` (with `m = card α`) is a uniform
ordering `τ : α ≃ Fin m`; its site of size `i` is the prefix `pre τ i = {x : τ x < i}`. Probabilities
are counts divided by `m!` (`card_orderings`).

* `card_fiber_equiv`: bijections `α ≃ β` that respect labellings `c : α → J`, `ι : β → J` with equal
  fiber sizes number `∏_j (fiber size)!`.
* `flag3`: for `u ⊆ y ⊆ w` of sizes `a ≤ b ≤ t`, the orderings with `pre a = u`, `pre b = y`,
  `pre t = w` number `a! (b-a)! (t-b)! (m-t)!`.

Consequences, in the language of the blueprint:

* CF1 `level_prob`: `P(X_a = u) = 1 / C(m, a)`.
* `transition`: given `X_a = u`, `X_t` is a uniform `(t-a)`-extension of `u`.
* CF3 `bridge`: given `X_a = u` and `X_t = w`, `X_b` is a uniform `(b-a)`-extension of `u` inside `w`.
* CF4 `superset_prob`: given `X_a = u` and `S ⊇ u` with `|S| = a + k`,
  `P(X_t ⊇ S | X_a = u) = (t-a)_k / (m-a)_k`, and each `w ⊇ S` is equally likely (`superset_count`).
-/

open Finset
open scoped Nat

namespace ChainModel

/-! ## Equivalences respecting a labelling -/

/-- The bijections `α ≃ β` carrying the labelling `c` to `ι` number `∏_j (card c⁻¹(j))!`. -/
theorem card_fiber_equiv {α β J : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [Fintype J] [DecidableEq J] (c : α → J) (ι : β → J)
    (h : ∀ j, Fintype.card {a // c a = j} = Fintype.card {b // ι b = j}) :
    Fintype.card {τ : α ≃ β // ∀ a, ι (τ a) = c a} = ∏ j, (Fintype.card {a // c a = j})! := by
  let E : {τ : α ≃ β // ∀ a, ι (τ a) = c a} ≃ ((j : J) → ({a // c a = j} ≃ {b // ι b = j})) :=
    { toFun := fun τ j => τ.1.subtypeEquiv (fun a => by rw [τ.2 a])
      invFun := fun e => ⟨Equiv.ofFiberEquiv e, fun a => Equiv.ofFiberEquiv_map e a⟩
      left_inv := by intro τ; ext a; rfl
      right_inv := by
        intro e; funext j; ext ⟨a, ha⟩; subst ha; rfl }
  rw [Fintype.card_congr E, Fintype.card_pi]
  apply Finset.prod_congr rfl; intro j _
  exact Fintype.card_equiv (Fintype.equivOfCardEq (h j))

/-! ## Four-valued levels -/

/-- The level of a point (or a rank) relative to three nested predicates. -/
def lvl (p q s : Prop) [Decidable p] [Decidable q] [Decidable s] : Fin 4 :=
  if p then 0 else if q then 1 else if s then 2 else 3

lemma lvl_eq_iff {p q s p' q' s' : Prop} [Decidable p] [Decidable q] [Decidable s]
    [Decidable p'] [Decidable q'] [Decidable s'] (hpq : p → q) (hqs : q → s)
    (hpq' : p' → q') (hqs' : q' → s') :
    lvl p q s = lvl p' q' s' ↔ (p ↔ p') ∧ (q ↔ q') ∧ (s ↔ s') := by
  unfold lvl
  by_cases hp : p <;> by_cases hq : q <;> by_cases hs : s <;>
    by_cases hp' : p' <;> by_cases hq' : q' <;> by_cases hs' : s' <;>
    simp_all (config := { decide := true })

lemma lvl_values {p q s : Prop} [Decidable p] [Decidable q] [Decidable s] (hpq : p → q)
    (hqs : q → s) :
    (lvl p q s = 0 ↔ p) ∧ (lvl p q s = 1 ↔ ¬p ∧ q) ∧ (lvl p q s = 2 ↔ ¬q ∧ s) ∧
      (lvl p q s = 3 ↔ ¬s) := by
  unfold lvl
  by_cases hp : p <;> by_cases hq : q <;> by_cases hs : s <;>
    simp_all (config := { decide := true })

/-! ## Orderings and prefixes -/

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The prefix of size `i` of an ordering: the points of rank `< i`. -/
def pre (τ : α ≃ Fin (Fintype.card α)) (i : ℕ) : Finset α :=
  univ.filter (fun x => ((τ x : Fin (Fintype.card α)) : ℕ) < i)

lemma mem_pre {τ : α ≃ Fin (Fintype.card α)} {i : ℕ} {x : α} :
    x ∈ pre τ i ↔ ((τ x : Fin (Fintype.card α)) : ℕ) < i := by
  simp [pre]

lemma card_rank_interval {m a b : ℕ} (hab : a ≤ b) (hbm : b ≤ m) :
    #(univ.filter (fun r : Fin m => a ≤ (r : ℕ) ∧ (r : ℕ) < b)) = b - a := by
  rw [← card_map Fin.valEmbedding]
  have : (univ.filter (fun r : Fin m => a ≤ (r : ℕ) ∧ (r : ℕ) < b)).map Fin.valEmbedding =
      Ico a b := by
    ext r
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Ico]
    constructor
    · rintro ⟨r', h, rfl⟩; exact h
    · intro h; exact ⟨⟨r, by omega⟩, h, rfl⟩
  rw [this, Nat.card_Ico]

theorem card_orderings : Fintype.card (α ≃ Fin (Fintype.card α)) = (Fintype.card α)! :=
  Fintype.card_equiv (Fintype.equivFin α)

/-- **The flag count.** For `u ⊆ y ⊆ w` of sizes `a, b, t`, the orderings whose prefixes of sizes
`a, b, t` are `u, y, w` number `a! (b-a)! (t-b)! (m-t)!`. -/
theorem flag3 {a b t : ℕ} {u y w : Finset α} (huy : u ⊆ y) (hyw : y ⊆ w)
    (hu : #u = a) (hy : #y = b) (hw : #w = t) :
    #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
      pre τ a = u ∧ pre τ b = y ∧ pre τ t = w)) =
      a ! * (b - a)! * (t - b)! * (Fintype.card α - t)! := by
  have hab : a ≤ b := hu ▸ hy ▸ card_le_card huy
  have hbt : b ≤ t := hy ▸ hw ▸ card_le_card hyw
  have htm : t ≤ Fintype.card α := hw ▸ card_le_univ w
  let c : α → Fin 4 := fun x => lvl (x ∈ u) (x ∈ y) (x ∈ w)
  let ι : Fin (Fintype.card α) → Fin 4 := fun r => lvl ((r : ℕ) < a) ((r : ℕ) < b) ((r : ℕ) < t)
  have hc := fun x => lvl_values (p := x ∈ u) (q := x ∈ y) (s := x ∈ w)
    (fun h => huy h) (fun h => hyw h)
  have hι := fun r : Fin (Fintype.card α) => lvl_values (p := (r : ℕ) < a) (q := (r : ℕ) < b)
    (s := (r : ℕ) < t) (fun h => by omega) (fun h => by omega)
  have hiff : ∀ τ : α ≃ Fin (Fintype.card α),
      (pre τ a = u ∧ pre τ b = y ∧ pre τ t = w) ↔ ∀ x, ι (τ x) = c x := by
    intro τ
    have e : ∀ x, ι (τ x) = c x ↔ (((τ x : Fin _) : ℕ) < a ↔ x ∈ u) ∧
        (((τ x : Fin _) : ℕ) < b ↔ x ∈ y) ∧ (((τ x : Fin _) : ℕ) < t ↔ x ∈ w) :=
      fun x => lvl_eq_iff (fun h => by omega) (fun h => by omega) (fun h => huy h)
        (fun h => hyw h)
    simp only [e, Finset.ext_iff, mem_pre, forall_and]
  have hfilter : univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
      pre τ a = u ∧ pre τ b = y ∧ pre τ t = w) =
      univ.filter (fun τ : α ≃ Fin (Fintype.card α) => ∀ x, ι (τ x) = c x) :=
    filter_congr (fun τ _ => hiff τ)
  -- fiber sizes of `c`
  have fc : ∀ j, Fintype.card {x // c x = j} = #(univ.filter (fun x => c x = j)) :=
    fun j => Fintype.card_subtype _
  have fι : ∀ j, Fintype.card {r // ι r = j} = #(univ.filter (fun r => ι r = j)) :=
    fun j => Fintype.card_subtype _
  have c0 : univ.filter (fun x => c x = 0) = u := by
    ext x; simp only [mem_filter, mem_univ, true_and]; exact (hc x).1
  have c1 : univ.filter (fun x => c x = 1) = y \ u := by
    ext x; simp only [mem_filter, mem_univ, true_and, mem_sdiff]; rw [(hc x).2.1]; tauto
  have c2 : univ.filter (fun x => c x = 2) = w \ y := by
    ext x; simp only [mem_filter, mem_univ, true_and, mem_sdiff]; rw [(hc x).2.2.1]; tauto
  have c3 : univ.filter (fun x => c x = 3) = univ \ w := by
    ext x; simp only [mem_filter, mem_univ, true_and, mem_sdiff]; exact (hc x).2.2.2
  have i0 : univ.filter (fun r => ι r = 0) =
      univ.filter (fun r : Fin (Fintype.card α) => 0 ≤ (r : ℕ) ∧ (r : ℕ) < a) := by
    ext r; simp only [mem_filter, mem_univ, true_and]; rw [(hι r).1]; omega
  have i1 : univ.filter (fun r => ι r = 1) =
      univ.filter (fun r : Fin (Fintype.card α) => a ≤ (r : ℕ) ∧ (r : ℕ) < b) := by
    ext r; simp only [mem_filter, mem_univ, true_and]; rw [(hι r).2.1]; omega
  have i2 : univ.filter (fun r => ι r = 2) =
      univ.filter (fun r : Fin (Fintype.card α) => b ≤ (r : ℕ) ∧ (r : ℕ) < t) := by
    ext r; simp only [mem_filter, mem_univ, true_and]; rw [(hι r).2.2.1]; omega
  have i3 : univ.filter (fun r => ι r = 3) =
      univ.filter (fun r : Fin (Fintype.card α) => t ≤ (r : ℕ) ∧ (r : ℕ) < Fintype.card α) := by
    ext r; simp only [mem_filter, mem_univ, true_and]; rw [(hι r).2.2.2]; omega
  have hfib : ∀ j, Fintype.card {x // c x = j} = Fintype.card {r // ι r = j} := by
    intro j
    rw [fc, fι]
    fin_cases j
    · show #(univ.filter (fun x => c x = 0)) = #(univ.filter (fun r => ι r = 0))
      rw [c0, i0, card_rank_interval (Nat.zero_le _) (by omega), hu]; omega
    · show #(univ.filter (fun x => c x = 1)) = #(univ.filter (fun r => ι r = 1))
      rw [c1, i1, card_rank_interval hab (by omega), card_sdiff_of_subset huy, hu, hy]
    · show #(univ.filter (fun x => c x = 2)) = #(univ.filter (fun r => ι r = 2))
      rw [c2, i2, card_rank_interval hbt htm, card_sdiff_of_subset hyw, hy, hw]
    · show #(univ.filter (fun x => c x = 3)) = #(univ.filter (fun r => ι r = 3))
      rw [c3, i3, card_rank_interval htm le_rfl, card_univ_sdiff, hw]
  rw [hfilter, ← Fintype.card_subtype, card_fiber_equiv c ι hfib, Fin.prod_univ_four, fc, fc, fc,
    fc]
  show (#(univ.filter (fun x => c x = 0)))! * (#(univ.filter (fun x => c x = 1)))! *
      (#(univ.filter (fun x => c x = 2)))! * (#(univ.filter (fun x => c x = 3)))! = _
  rw [c0, c1, c2, c3, card_sdiff_of_subset huy, card_sdiff_of_subset hyw, card_univ_sdiff, hu, hy,
    hw]

/-! ## Marginals, transitions and bridges -/

lemma card_pre (τ : α ≃ Fin (Fintype.card α)) {i : ℕ} (hi : i ≤ Fintype.card α) :
    #(pre τ i) = i := by
  have h : #(pre τ i) = #(univ.filter (fun r : Fin (Fintype.card α) => 0 ≤ (r : ℕ) ∧ (r : ℕ) < i)) := by
    apply card_equiv τ
    intro x; simp [pre]
  rw [h, card_rank_interval (Nat.zero_le _) hi, Nat.sub_zero]

theorem level_count {a : ℕ} {u : Finset α} (hu : #u = a) :
    #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a = u)) =
      a ! * (Fintype.card α - a)! := by
  have h := flag3 (Subset.refl u) (Subset.refl u) hu hu hu
  simp only [and_self, Nat.sub_self, Nat.factorial_zero, mul_one] at h
  exact h

/-- **CF1.** `P(X_a = u) = 1 / C(m, a)`. -/
theorem level_prob {a : ℕ} {u : Finset α} (hu : #u = a) :
    #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a = u)) *
      (Fintype.card α).choose a = Fintype.card (α ≃ Fin (Fintype.card α)) := by
  have ha : a ≤ Fintype.card α := hu ▸ card_le_univ u
  rw [level_count hu, card_orderings, ← Nat.choose_mul_factorial_mul_factorial ha]
  ring

theorem pair_count {a t : ℕ} {u w : Finset α} (huw : u ⊆ w) (hu : #u = a) (hw : #w = t) :
    #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a = u ∧ pre τ t = w)) =
      a ! * (t - a)! * (Fintype.card α - t)! := by
  have h := flag3 (Subset.refl u) huw hu hu hw
  simp only [and_self_left, Nat.sub_self, Nat.factorial_zero, mul_one] at h
  exact h

/-- Given `X_a = u`, the site `X_t` is a uniform `(t-a)`-extension of `u`:
`P(X_t = w | X_a = u) = 1 / C(m-a, t-a)` for every `w ⊇ u` of size `t`. -/
theorem transition {a t : ℕ} {u w : Finset α} (huw : u ⊆ w) (hu : #u = a) (hw : #w = t) :
    #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a = u ∧ pre τ t = w)) *
      (Fintype.card α - a).choose (t - a) =
      #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a = u)) := by
  have hat : a ≤ t := hu ▸ hw ▸ card_le_card huw
  have htm : t ≤ Fintype.card α := hw ▸ card_le_univ w
  rw [pair_count huw hu hw, level_count hu]
  have h := Nat.choose_mul_factorial_mul_factorial (n := Fintype.card α - a) (k := t - a)
    (by omega)
  rw [show Fintype.card α - a - (t - a) = Fintype.card α - t by omega] at h
  rw [← h]; ring

/-- Given `X_a = v`, the past site `X_i` (`i ≤ a`) is a uniform `i`-subset of `v`:
`P(X_i = y | X_a = v) = 1 / C(a, i)`. This is the uniform deletion order below `v`. -/
theorem past_level {i a : ℕ} {y v : Finset α} (hyv : y ⊆ v) (hy : #y = i) (hv : #v = a) :
    #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ i = y ∧ pre τ a = v)) *
      a.choose i =
      #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a = v)) := by
  have hia : i ≤ a := hy ▸ hv ▸ card_le_card hyv
  rw [pair_count hyv hy hv, level_count hv, ← Nat.choose_mul_factorial_mul_factorial hia]
  ring

/-- **CF3 (bridges).** Given `X_a = u` and `X_t = w`, the site `X_b` is a uniform `(b-a)`-extension
of `u` inside `w`: `P(X_b = y | X_a = u, X_t = w) = 1 / C(t-a, b-a)`. -/
theorem bridge {a b t : ℕ} {u y w : Finset α} (huy : u ⊆ y) (hyw : y ⊆ w)
    (hu : #u = a) (hy : #y = b) (hw : #w = t) :
    #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
      pre τ a = u ∧ pre τ b = y ∧ pre τ t = w)) * (t - a).choose (b - a) =
      #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a = u ∧ pre τ t = w)) := by
  have hab : a ≤ b := hu ▸ hy ▸ card_le_card huy
  have hbt : b ≤ t := hy ▸ hw ▸ card_le_card hyw
  rw [flag3 huy hyw hu hy hw, pair_count (huy.trans hyw) hu hw]
  have h := Nat.choose_mul_factorial_mul_factorial (n := t - a) (k := b - a) (by omega)
  rw [show t - a - (b - a) = t - b by omega] at h
  rw [← h]; ring

/-- A `q`-set has `C(m - q, t - q)` supersets of size `t`. -/
lemma card_supersets {P : Finset α} {t : ℕ} (hPt : #P ≤ t) :
    #((powersetCard t (univ : Finset α)).filter (fun D => P ⊆ D)) =
      (Fintype.card α - #P).choose (t - #P) := by
  have hbij : #((powersetCard t (univ : Finset α)).filter (fun D => P ⊆ D)) =
      #(powersetCard (t - #P) (univ \ P)) := by
    apply card_nbij' (fun D => D \ P) (fun C => P ∪ C)
    · intro D hD
      simp only [coe_filter, mem_powersetCard, subset_univ, true_and, Set.mem_setOf_eq] at hD
      simp only [mem_coe, mem_powersetCard]
      refine ⟨fun x hx => by simp [(mem_sdiff.mp hx).2], ?_⟩
      have := card_sdiff_add_card_eq_card hD.2; omega
    · intro C hC
      simp only [mem_coe, mem_powersetCard] at hC
      simp only [coe_filter, mem_powersetCard, subset_univ, true_and, Set.mem_setOf_eq]
      have hdisj : Disjoint P C := by
        rw [disjoint_left]; intro x hxP hxC; exact (mem_sdiff.mp (hC.1 hxC)).2 hxP
      refine ⟨by rw [card_union_of_disjoint hdisj, hC.2]; omega, subset_union_left⟩
    · intro D hD
      simp only [coe_filter, mem_powersetCard, subset_univ, true_and, Set.mem_setOf_eq] at hD
      simp only [union_sdiff_of_subset hD.2]
    · intro C hC
      simp only [mem_coe, mem_powersetCard] at hC
      ext x; simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨h | h, hx⟩
        · exact absurd h hx
        · exact h
      · intro hx; exact ⟨Or.inr hx, (mem_sdiff.mp (hC.1 hx)).2⟩
  rw [hbij, card_powersetCard, card_univ_sdiff]

/-- Given `X_a = u` and `S ⊇ u` of size `s ≤ t`, the orderings with `X_t ⊇ S` number
`C(m-s, t-s) · a! (t-a)! (m-t)!`; each admissible `w` contributes the same amount. -/
theorem superset_count {a s t : ℕ} {u S : Finset α} (huS : u ⊆ S) (hu : #u = a) (hS : #S = s)
    (hst : s ≤ t) (htm : t ≤ Fintype.card α) :
    #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a = u ∧ S ⊆ pre τ t)) =
      (Fintype.card α - s).choose (t - s) * (a ! * (t - a)! * (Fintype.card α - t)!) := by
  rw [card_eq_sum_card_fiberwise (f := fun τ => pre τ t)
    (t := (powersetCard t (univ : Finset α)).filter (fun D => S ⊆ D))]
  · have hterm : ∀ w ∈ (powersetCard t (univ : Finset α)).filter (fun D => S ⊆ D),
        #((univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a = u ∧ S ⊆ pre τ t)).filter
          (fun τ => pre τ t = w)) = a ! * (t - a)! * (Fintype.card α - t)! := by
      intro w hw
      simp only [mem_filter, mem_powersetCard, subset_univ, true_and] at hw
      rw [filter_filter, ← pair_count (huS.trans hw.2) hu hw.1]
      congr 1
      apply filter_congr; intro τ _
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3 ▸ hw.2⟩, h3⟩
    rw [sum_congr rfl hterm, sum_const, smul_eq_mul, card_supersets (hS ▸ hst), hS]
  · intro τ hτ
    try simp only [mem_coe] at hτ ⊢
    simp only [mem_filter, mem_univ, true_and] at hτ
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
    exact ⟨card_pre τ htm, hτ.2⟩

/-- **CF4 (supersets).** `P(X_t ⊇ S | X_a = u) = (t-a)_k / (m-a)_k` for `S ⊇ u` with
`|S| = a + k ≤ t`; for `k = 2` this is `(t-a)(t-a-1) / ((m-a)(m-a-1))`. -/
theorem superset_prob {a s t : ℕ} {u S : Finset α} (huS : u ⊆ S) (hu : #u = a) (hS : #S = s)
    (hst : s ≤ t) (htm : t ≤ Fintype.card α) :
    #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a = u ∧ S ⊆ pre τ t)) *
      (Fintype.card α - a).descFactorial (s - a) =
      #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a = u)) *
        (t - a).descFactorial (s - a) := by
  have has : a ≤ s := hu ▸ hS ▸ card_le_card huS
  rw [superset_count huS hu hS hst htm, level_count hu]
  have h1 := Nat.choose_mul_factorial_mul_factorial (n := Fintype.card α - s) (k := t - s)
    (by omega)
  rw [show Fintype.card α - s - (t - s) = Fintype.card α - t by omega] at h1
  have h2 := Nat.factorial_mul_descFactorial (n := Fintype.card α - a) (k := s - a) (by omega)
  rw [show Fintype.card α - a - (s - a) = Fintype.card α - s by omega] at h2
  have h3 := Nat.factorial_mul_descFactorial (n := t - a) (k := s - a) (by omega)
  rw [show t - a - (s - a) = t - s by omega] at h3
  apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (t - s))
  calc (Fintype.card α - s).choose (t - s) * (a ! * (t - a)! * (Fintype.card α - t)!) *
        (Fintype.card α - a).descFactorial (s - a) * (t - s)!
      = a ! * (t - a)! * ((Fintype.card α - s).choose (t - s) * (t - s)! *
          (Fintype.card α - t)!) * (Fintype.card α - a).descFactorial (s - a) := by ring
    _ = a ! * (t - a)! * ((Fintype.card α - s)! *
          (Fintype.card α - a).descFactorial (s - a)) := by rw [h1]; ring
    _ = a ! * (t - a)! * (Fintype.card α - a)! := by rw [h2]
    _ = a ! * (Fintype.card α - a)! * ((t - s)! * (t - a).descFactorial (s - a)) := by
          rw [h3]; ring
    _ = a ! * (Fintype.card α - a)! * (t - a).descFactorial (s - a) * (t - s)! := by ring

/-! ## The Markov property (CF2) -/

/-- The map that follows `τ₁` on `v` and `τ₂` off `v`. -/
def spliceFun (v : Finset α) (τ₁ τ₂ : α ≃ Fin (Fintype.card α)) : α → Fin (Fintype.card α) :=
  fun x => if x ∈ v then τ₁ x else τ₂ x

/-- Splice two orderings along `v`: an ordering whenever both have prefix `v` (`splice_apply`). -/
noncomputable def splice (v : Finset α) (τ₁ τ₂ : α ≃ Fin (Fintype.card α)) :
    α ≃ Fin (Fintype.card α) :=
  if h : Function.Bijective (spliceFun v τ₁ τ₂) then Equiv.ofBijective _ h else τ₁

lemma splice_bij {a : ℕ} {v : Finset α} {τ₁ τ₂ : α ≃ Fin (Fintype.card α)}
    (h₁ : pre τ₁ a = v) (h₂ : pre τ₂ a = v) : Function.Bijective (spliceFun v τ₁ τ₂) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, (Fintype.card_fin _).symm⟩
  have m1 : ∀ z, z ∈ v ↔ ((τ₁ z : Fin _) : ℕ) < a := fun z => by rw [← h₁, mem_pre]
  have m2 : ∀ z, z ∈ v ↔ ((τ₂ z : Fin _) : ℕ) < a := fun z => by rw [← h₂, mem_pre]
  intro x y hxy
  simp only [spliceFun] at hxy
  by_cases hx : x ∈ v <;> by_cases hy : y ∈ v <;> simp only [hx, hy, if_true, if_false] at hxy
  · exact τ₁.injective hxy
  · exfalso
    have k1 := (m1 x).1 hx
    have k2 : ¬ ((τ₂ y : Fin _) : ℕ) < a := fun h => hy ((m2 y).2 h)
    rw [hxy] at k1; exact k2 k1
  · exfalso
    have k1 := (m1 y).1 hy
    have k2 : ¬ ((τ₂ x : Fin _) : ℕ) < a := fun h => hx ((m2 x).2 h)
    rw [← hxy] at k1; exact k2 k1
  · exact τ₂.injective hxy

lemma splice_apply {a : ℕ} {v : Finset α} {τ₁ τ₂ : α ≃ Fin (Fintype.card α)}
    (h₁ : pre τ₁ a = v) (h₂ : pre τ₂ a = v) (x : α) :
    splice v τ₁ τ₂ x = if x ∈ v then τ₁ x else τ₂ x := by
  unfold splice; rw [dif_pos (splice_bij h₁ h₂)]; rfl

lemma pre_splice_low {a : ℕ} {v : Finset α} {τ₁ τ₂ : α ≃ Fin (Fintype.card α)}
    (h₁ : pre τ₁ a = v) (h₂ : pre τ₂ a = v) {i : ℕ} (hi : i ≤ a) :
    pre (splice v τ₁ τ₂) i = pre τ₁ i := by
  ext x; rw [mem_pre, mem_pre, splice_apply h₁ h₂]
  split_ifs with hx
  · rfl
  · have k1 : ¬ ((τ₁ x : Fin _) : ℕ) < a := fun h => hx (by rw [← h₁, mem_pre]; exact h)
    have k2 : ¬ ((τ₂ x : Fin _) : ℕ) < a := fun h => hx (by rw [← h₂, mem_pre]; exact h)
    constructor <;> intro h <;> omega

lemma pre_splice_high {a : ℕ} {v : Finset α} {τ₁ τ₂ : α ≃ Fin (Fintype.card α)}
    (h₁ : pre τ₁ a = v) (h₂ : pre τ₂ a = v) {i : ℕ} (hi : a ≤ i) :
    pre (splice v τ₁ τ₂) i = pre τ₂ i := by
  ext x; rw [mem_pre, mem_pre, splice_apply h₁ h₂]
  split_ifs with hx
  · have k1 : ((τ₁ x : Fin _) : ℕ) < a := by rw [← h₁, mem_pre] at hx; exact hx
    have k2 : ((τ₂ x : Fin _) : ℕ) < a := by rw [← h₂, mem_pre] at hx; exact hx
    constructor <;> intro h <;> omega
  · rfl

lemma splice_splice {a : ℕ} {v : Finset α} {τ₁ τ₂ : α ≃ Fin (Fintype.card α)}
    (h₁ : pre τ₁ a = v) (h₂ : pre τ₂ a = v) :
    splice v (splice v τ₁ τ₂) (splice v τ₂ τ₁) = τ₁ := by
  have s₁ : pre (splice v τ₁ τ₂) a = v := by rw [pre_splice_low h₁ h₂ le_rfl, h₁]
  have s₂ : pre (splice v τ₂ τ₁) a = v := by rw [pre_splice_low h₂ h₁ le_rfl, h₂]
  ext x
  rw [splice_apply s₁ s₂, splice_apply h₁ h₂, splice_apply h₂ h₁]
  split_ifs <;> rfl

/-- **CF2 (Markov property).** Given `X_a = v`, any event of the past (a property of the prefixes
of size `≤ a`) and any event of the future (prefixes of size `≥ a`) are independent:
`#(v ∧ P ∧ Q) · #v = #(v ∧ P) · #(v ∧ Q)`. -/
theorem markov {a : ℕ} {v : Finset α} (P Q : (ℕ → Finset α) → Prop)
    [DecidablePred P] [DecidablePred Q]
    (hP : ∀ f g : ℕ → Finset α, (∀ i, i ≤ a → f i = g i) → (P f ↔ P g))
    (hQ : ∀ f g : ℕ → Finset α, (∀ i, a ≤ i → f i = g i) → (Q f ↔ Q g)) :
    #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a = v ∧ P (pre τ) ∧ Q (pre τ))) *
      #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a = v)) =
      #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a = v ∧ P (pre τ))) *
        #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a = v ∧ Q (pre τ))) := by
  rw [← card_product, ← card_product]
  apply card_nbij' (fun p => (splice v p.1 p.2, splice v p.2 p.1))
    (fun p => (splice v p.1 p.2, splice v p.2 p.1))
  · rintro ⟨σ₁, σ₂⟩ hp
    simp only [coe_product, coe_filter, mem_univ, true_and, Set.mem_prod, Set.mem_setOf_eq] at hp ⊢
    obtain ⟨⟨h1, hP1, hQ1⟩, h2⟩ := hp
    refine ⟨⟨by rw [pre_splice_low h1 h2 le_rfl, h1], ?_⟩, ⟨by rw [pre_splice_low h2 h1 le_rfl, h2], ?_⟩⟩
    · exact (hP _ _ (fun i hi => by rw [pre_splice_low h1 h2 hi])).2 hP1
    · exact (hQ _ _ (fun i hi => by rw [pre_splice_high h2 h1 hi])).2 hQ1
  · rintro ⟨τ₁, τ₂⟩ hp
    simp only [coe_product, coe_filter, mem_univ, true_and, Set.mem_prod, Set.mem_setOf_eq] at hp ⊢
    obtain ⟨⟨h1, hP1⟩, ⟨h2, hQ2⟩⟩ := hp
    refine ⟨⟨by rw [pre_splice_low h1 h2 le_rfl, h1], ?_, ?_⟩, by rw [pre_splice_low h2 h1 le_rfl, h2]⟩
    · exact (hP _ _ (fun i hi => by rw [pre_splice_low h1 h2 hi])).2 hP1
    · exact (hQ _ _ (fun i hi => by rw [pre_splice_high h1 h2 hi])).2 hQ2
  · rintro ⟨σ₁, σ₂⟩ hp
    simp only [coe_product, coe_filter, mem_univ, true_and, Set.mem_prod, Set.mem_setOf_eq] at hp
    obtain ⟨⟨h1, -, -⟩, h2⟩ := hp
    simp only [Prod.mk.injEq]
    exact ⟨splice_splice h1 h2, splice_splice h2 h1⟩
  · rintro ⟨τ₁, τ₂⟩ hp
    simp only [coe_product, coe_filter, mem_univ, true_and, Set.mem_prod, Set.mem_setOf_eq] at hp
    obtain ⟨⟨h1, -⟩, ⟨h2, -⟩⟩ := hp
    simp only [Prod.mk.injEq]
    exact ⟨splice_splice h1 h2, splice_splice h2 h1⟩

end ChainModel

