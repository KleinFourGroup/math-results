import ClosureSystems.PoolChain

/-!
# Pivot glue on the chain model (C8 inclusion, C9 items 2 and 5)

Three steps of Proposition V (notes/one_log_blueprint.md) that were still Proof after
Research/PoolChain.lean:

* **C9 item 2, the case analysis behind `≥ 1/2`.** At a singleton pivot `v = X_b` with source `u ⊆ v`
  and label `x = x(u) ∉ v`, every live site above `v` either contains `x` or is an exception of `u`.
  `pivot_future`: from any site `v` and point `x ∉ v`, if the live sites above `v` that omit `x` lie in a
  family `E`, the chance of a live site in `(b, H]` given `X_b = v` is at most `((H - b) + |E|)/(m - b)`.
  `pivot_no_hit_pool` feeds this into `PoolChain.no_hit_pivot` with `E = exc(u)`: if every pivot's source
  has at most `Ex` exceptions and `2 ((H - b) + Ex) ≤ m - b`, then `E[1_pivot h(X_b)] ≤ 2 p₀`.
* **C9 item 5, the mid part of `ξ`.** `mid_xi`: the chance that some live site `u` at a height
  `a ∈ [lo, b]` has a mid exception inside `X_b` is at most
  `Σ_a Σ_{u ∈ C_a} P(X_a = u) |midExc(u)| (b-a)(b-a-1)/((m-a)(m-a-1))`.
* **C8, the inclusion `η' ≤ h + e + ξ`.** `miss_inclusion`: at a singleton pivot, a past that misses the
  cleaned family `F'` either visits no live site, or visits a live site whose label lies in `v`, or visits
  a deleted site.
-/

open Finset
open scoped Nat

namespace PivotGlue

open ChainModel PoolChain

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ## C9 item 2 -/

lemma le_choose_two {n : ℕ} (hn : 3 ≤ n) : n ≤ n.choose 2 := by
  rw [Nat.choose_two_right, Nat.le_div_iff_mul_le (by norm_num)]
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 3 := ⟨n - 3, by omega⟩
  rw [show j + 3 - 1 = j + 2 by omega]
  nlinarith

/-- **The future of a site with a required point.** If every live site `q ⊋ v` of size `≤ H` that omits
`x` lies in `E`, then `P(live site in (b, H] | X_b = v) ≤ ((H - b) + |E|)/(m - b)`. -/
theorem pivot_future (C : Finset (Finset α)) {b H : ℕ} {v : Finset α} {x : α} (E : Finset (Finset α))
    (hv : #v = b) (hx : x ∉ v) (hbH : b < H) (hH : H ≤ Fintype.card α)
    (hm3 : b + 3 ≤ Fintype.card α) (hhalf : 2 * (H - b) ≤ Fintype.card α - b)
    (hcover : ∀ q ∈ C, v ⊂ q → #q ≤ H → x ∉ q → q ∈ E) :
    (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
        pre τ b = v ∧ ∃ i ∈ Ioc b H, pre τ i ∈ C)) : ℝ) ≤
      (((H - b : ℕ) : ℝ) + #E) / ((Fintype.card α - b : ℕ) : ℝ) *
        #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v)) := by
  set C' := C.filter (fun q => #q ≤ H) with hC'
  have hev : univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
      pre τ b = v ∧ ∃ i ∈ Ioc b H, pre τ i ∈ C) =
      univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
        pre τ b = v ∧ ∃ i ∈ Ioc b H, pre τ i ∈ C') := by
    apply filter_congr; intro τ _
    constructor
    · rintro ⟨h1, i, hi, hiC⟩
      refine ⟨h1, i, hi, mem_filter.mpr ⟨hiC, ?_⟩⟩
      have hiH := (mem_Ioc.mp hi).2
      rw [card_pre τ (by omega)]; exact hiH
    · rintro ⟨h1, i, hi, hiC⟩; exact ⟨h1, i, hi, (mem_filter.mp hiC).1⟩
  rw [hev]
  have hrp := restart_prob C' (fun _ => some x) (u := v) (a := b) (H := H) hv
    (by intro y hy; simp only [Option.some.injEq] at hy; rw [← hy]; exact hx) hbH hH (by omega)
    hhalf
  refine hrp.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  have hexc : exc C' (fun _ => some x) v ⊆ E := by
    intro q hq
    simp only [exc, hC', mem_filter, Option.some.injEq] at hq
    exact hcover q hq.1.1 hq.2.1 hq.1.2 (hq.2.2 x rfl)
  have hdisj : Disjoint (badUp C' (fun _ => some x) v) (midExc C' (fun _ => some x) v) := by
    rw [disjoint_left]; intro q h1 h2
    simp only [badUp, midExc, mem_filter] at h1 h2
    omega
  have hcard : #(badUp C' (fun _ => some x) v) + #(midExc C' (fun _ => some x) v) ≤ #E := by
    rw [← card_union_of_disjoint hdisj]
    apply card_le_card
    intro q hq
    rcases mem_union.mp hq with h | h
    · exact hexc (mem_filter.mp h).1
    · exact hexc (mem_filter.mp h).1
  have hmb : (0 : ℝ) < ((Fintype.card α - b : ℕ) : ℝ) := by
    have : 0 < Fintype.card α - b := by omega
    exact_mod_cast this
  have hc2 : ((Fintype.card α - b : ℕ) : ℝ) ≤ (((Fintype.card α - b).choose 2 : ℕ) : ℝ) := by
    exact_mod_cast le_choose_two (by omega)
  have hmid : (#(midExc C' (fun _ => some x) v) : ℝ) / (((Fintype.card α - b).choose 2 : ℕ) : ℝ) ≤
      (#(midExc C' (fun _ => some x) v) : ℝ) / ((Fintype.card α - b : ℕ) : ℝ) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) hmb hc2
  have hcardR : (#(badUp C' (fun _ => some x) v) : ℝ) + #(midExc C' (fun _ => some x) v) ≤ #E := by
    exact_mod_cast hcard
  have hsum : (#(badUp C' (fun _ => some x) v) : ℝ) / ((Fintype.card α - b : ℕ) : ℝ) +
      (#(midExc C' (fun _ => some x) v) : ℝ) / ((Fintype.card α - b : ℕ) : ℝ) ≤
      (#E : ℝ) / ((Fintype.card α - b : ℕ) : ℝ) := by
    rw [← add_div]; exact div_le_div_of_nonneg_right hcardR hmb.le
  rw [add_div]
  linarith

/-- **At least half of the futures are empty.** Under `2 ((H - b) + |E|) ≤ m - b`, the hypothesis of
`PoolChain.no_hit_pivot` holds at `v`. -/
theorem pivot_half (C : Finset (Finset α)) {b H : ℕ} {v : Finset α} {x : α} (E : Finset (Finset α))
    (hv : #v = b) (hx : x ∉ v) (hbH : b < H) (hH : H ≤ Fintype.card α)
    (hm3 : b + 3 ≤ Fintype.card α) (hsmall : 2 * ((H - b) + #E) ≤ Fintype.card α - b)
    (hcover : ∀ q ∈ C, v ⊂ q → #q ≤ H → x ∉ q → q ∈ E) :
    #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v)) ≤
      2 * #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
        pre τ b = v ∧ ∀ i ∈ Ioc b H, pre τ i ∉ C)) := by
  have hfut := pivot_future C E hv hx hbH hH hm3 (by omega) hcover
  set S := univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v) with hS
  have hsplit := card_filter_add_card_filter_not (s := S) (fun τ => ∃ i ∈ Ioc b H, pre τ i ∈ C)
  have h1 : S.filter (fun τ => ∃ i ∈ Ioc b H, pre τ i ∈ C) =
      univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v ∧ ∃ i ∈ Ioc b H, pre τ i ∈ C) := by
    rw [hS, filter_filter]
  have h2 : S.filter (fun τ => ¬ ∃ i ∈ Ioc b H, pre τ i ∈ C) =
      univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v ∧ ∀ i ∈ Ioc b H, pre τ i ∉ C) := by
    rw [hS, filter_filter]; apply filter_congr; intro τ _; push_neg; rfl
  rw [h1, h2] at hsplit
  have hmb : (0 : ℝ) < ((Fintype.card α - b : ℕ) : ℝ) := by
    have : 0 < Fintype.card α - b := by omega
    exact_mod_cast this
  have hratio : (((H - b : ℕ) : ℝ) + #E) / ((Fintype.card α - b : ℕ) : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hmb]
    have : ((2 * ((H - b) + #E) : ℕ) : ℝ) ≤ ((Fintype.card α - b : ℕ) : ℝ) := by exact_mod_cast hsmall
    push_cast at this
    linarith
  have hhit : (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
      pre τ b = v ∧ ∃ i ∈ Ioc b H, pre τ i ∈ C)) : ℝ) ≤ (1 / 2) * #S :=
    hfut.trans (mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg _))
  have hsplitR : (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
      pre τ b = v ∧ ∃ i ∈ Ioc b H, pre τ i ∈ C)) : ℝ) +
      #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
        pre τ b = v ∧ ∀ i ∈ Ioc b H, pre τ i ∉ C)) = #S := by exact_mod_cast hsplit
  have : (#S : ℝ) ≤ 2 * #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
      pre τ b = v ∧ ∀ i ∈ Ioc b H, pre τ i ∉ C)) := by linarith
  exact_mod_cast this

/-- **No hit through a singleton pivot, for the pool (C9 item 2).** Each pivot `v` (size `b`) has a source
`src v ∈ C` with `src v ⊆ v` whose label `x(src v)` lies outside `v`. If every source has at most `Ex`
exceptions and `2 ((H - b) + Ex) ≤ m - b`, then
`Σ_{v ∈ Piv} P(X_b = v, no live site in [lo, b]) ≤ 2 P(no live site in [lo, H])`. -/
theorem pivot_no_hit_pool (C : Finset (Finset α)) (lab : Finset α → Option α) {lo b H Ex : ℕ}
    (Piv : Finset (Finset α)) (src : Finset α → Finset α) (lbl : Finset α → α)
    (hlob : lo ≤ b) (hbH : b < H) (hH : H ≤ Fintype.card α) (hm3 : b + 3 ≤ Fintype.card α)
    (hPiv : ∀ v ∈ Piv, #v = b) (hsrc : ∀ v ∈ Piv, src v ⊆ v)
    (hlbl : ∀ v ∈ Piv, lab (src v) = some (lbl v) ∧ lbl v ∉ v)
    (hEx : ∀ v ∈ Piv, #(exc C lab (src v)) ≤ Ex) (hsmall : 2 * ((H - b) + Ex) ≤ Fintype.card α - b) :
    ∑ v ∈ Piv, #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
        pre τ b = v ∧ ∀ i ∈ Icc lo b, pre τ i ∉ C)) ≤
      2 * #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => ∀ i ∈ Icc lo H, pre τ i ∉ C)) := by
  apply no_hit_pivot C Piv hlob hbH.le hPiv
  intro v hv
  apply pivot_half C (x := lbl v) (exc C lab (src v)) (hPiv v hv) (hlbl v hv).2 hbH hH hm3
  · have := hEx v hv; omega
  · intro q hq hvq _ hxq
    simp only [exc, mem_filter]
    refine ⟨hq, Finset.ssubset_of_subset_of_ssubset (hsrc v hv) hvq, ?_⟩
    intro y hy
    rw [(hlbl v hv).1, Option.some.injEq] at hy
    rw [← hy]; exact hxq

/-! ## C9 item 5 -/

lemma desc_ratio_two (B M : ℕ) (hBM : B ≤ M) : ∀ k, 2 ≤ k →
    B.descFactorial k * M.descFactorial 2 ≤ B.descFactorial 2 * M.descFactorial k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact le_refl _
  | succ k hk ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
    calc (B - k) * B.descFactorial k * M.descFactorial 2
        = (B - k) * (B.descFactorial k * M.descFactorial 2) := by ring
      _ ≤ (M - k) * (B.descFactorial 2 * M.descFactorial k) := Nat.mul_le_mul (by omega) ih
      _ = B.descFactorial 2 * ((M - k) * M.descFactorial k) := by ring

/-- One mid exception: `P(X_a = u, q ⊆ X_b) ≤ P(X_a = u) (b-a)(b-a-1)/((m-a)(m-a-1))`. -/
lemma mid_one {a b : ℕ} {u q : Finset α} (hu : #u = a) (huq : u ⊂ q) (hq : #u + 2 ≤ #q)
    (hab : a ≤ b) (hb : b + 2 ≤ Fintype.card α) :
    (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a = u ∧ q ⊆ pre τ b)) : ℝ) ≤
      (((b - a).descFactorial 2 : ℕ) : ℝ) / (((Fintype.card α - a).descFactorial 2 : ℕ) : ℝ) *
        #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a = u)) := by
  have hD2 : (0 : ℝ) < (((Fintype.card α - a).descFactorial 2 : ℕ) : ℝ) := by
    have : 0 < (Fintype.card α - a).descFactorial 2 := Nat.descFactorial_pos.mpr (by omega)
    exact_mod_cast this
  rcases le_or_gt (#q) b with hqb | hqb
  · have hsp := superset_prob huq.subset hu rfl hqb (by omega)
    have hk : 2 ≤ #q - a := by omega
    have hrat := desc_ratio_two (b - a) (Fintype.card α - a) (by omega) (#q - a) hk
    have hDk : 0 < (Fintype.card α - a).descFactorial (#q - a) :=
      Nat.descFactorial_pos.mpr (by have := card_le_univ q; omega)
    -- #ev · D(m-a,2) ≤ #{u} · D(b-a,2)
    have key : #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a = u ∧ q ⊆ pre τ b)) *
        (Fintype.card α - a).descFactorial 2 ≤
        #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a = u)) * (b - a).descFactorial 2 := by
      apply Nat.le_of_mul_le_mul_right _ hDk
      calc #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a = u ∧ q ⊆ pre τ b)) *
            (Fintype.card α - a).descFactorial 2 * (Fintype.card α - a).descFactorial (#q - a)
          = (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a = u ∧ q ⊆ pre τ b)) *
              (Fintype.card α - a).descFactorial (#q - a)) * (Fintype.card α - a).descFactorial 2 := by
            ring
        _ = #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a = u)) *
              ((b - a).descFactorial (#q - a) * (Fintype.card α - a).descFactorial 2) := by
            rw [hsp]; ring
        _ ≤ #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a = u)) *
              ((b - a).descFactorial 2 * (Fintype.card α - a).descFactorial (#q - a)) :=
            Nat.mul_le_mul_left _ hrat
        _ = _ := by ring
    have keyR : (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a = u ∧ q ⊆ pre τ b)) : ℝ) *
        (((Fintype.card α - a).descFactorial 2 : ℕ) : ℝ) ≤
        (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a = u)) : ℝ) *
          (((b - a).descFactorial 2 : ℕ) : ℝ) := by exact_mod_cast key
    rw [div_mul_eq_mul_div, le_div_iff₀ hD2]
    linarith
  · have hempty : univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a = u ∧ q ⊆ pre τ b) = ∅ := by
      rw [filter_eq_empty_iff]
      rintro τ _ ⟨_, hsub⟩
      have := card_le_card hsub
      rw [card_pre τ (by omega)] at this
      omega
    rw [hempty, card_empty, Nat.cast_zero]
    positivity

/-- **The mid part of `ξ` (C9 item 5).** -/
theorem mid_xi (C : Finset (Finset α)) (lab : Finset α → Option α) {lo b : ℕ}
    (hb : b + 2 ≤ Fintype.card α) :
    (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
        ∃ a ∈ Icc lo b, pre τ a ∈ C ∧ ∃ q ∈ midExc C lab (pre τ a), q ⊆ pre τ b)) : ℝ) ≤
      ∑ a ∈ Icc lo b, ∑ u ∈ C.filter (fun u => #u = a),
        (#(midExc C lab u) : ℝ) *
          ((((b - a).descFactorial 2 : ℕ) : ℝ) / (((Fintype.card α - a).descFactorial 2 : ℕ) : ℝ)) *
          #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a = u)) := by
  have hsub : univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
      ∃ a ∈ Icc lo b, pre τ a ∈ C ∧ ∃ q ∈ midExc C lab (pre τ a), q ⊆ pre τ b) ⊆
      (Icc lo b).biUnion (fun a => (C.filter (fun u => #u = a)).biUnion (fun u =>
        (midExc C lab u).biUnion (fun q =>
          univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a = u ∧ q ⊆ pre τ b)))) := by
    intro τ hτ
    simp only [mem_filter, mem_univ, true_and] at hτ
    obtain ⟨a, ha, haC, q, hq, hqb⟩ := hτ
    simp only [mem_biUnion, mem_filter, mem_univ, true_and]
    exact ⟨a, ha, pre τ a, ⟨haC, card_pre τ (by have := (mem_Icc.mp ha).2; omega)⟩, q, hq, rfl, hqb⟩
  have hN := (card_le_card hsub).trans (card_biUnion_le)
  have hN' : #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
      ∃ a ∈ Icc lo b, pre τ a ∈ C ∧ ∃ q ∈ midExc C lab (pre τ a), q ⊆ pre τ b)) ≤
      ∑ a ∈ Icc lo b, ∑ u ∈ C.filter (fun u => #u = a), ∑ q ∈ midExc C lab u,
        #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a = u ∧ q ⊆ pre τ b)) := by
    refine hN.trans (sum_le_sum (fun a _ => card_biUnion_le.trans (sum_le_sum (fun u _ => ?_))))
    exact card_biUnion_le
  have hNR : (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
      ∃ a ∈ Icc lo b, pre τ a ∈ C ∧ ∃ q ∈ midExc C lab (pre τ a), q ⊆ pre τ b)) : ℝ) ≤
      ∑ a ∈ Icc lo b, ∑ u ∈ C.filter (fun u => #u = a), ∑ q ∈ midExc C lab u,
        (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a = u ∧ q ⊆ pre τ b)) : ℝ) := by
    exact_mod_cast hN'
  refine hNR.trans (sum_le_sum (fun a ha => sum_le_sum (fun u hu => ?_)))
  simp only [mem_filter] at hu
  have hab := (mem_Icc.mp ha).2
  calc ∑ q ∈ midExc C lab u,
        (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a = u ∧ q ⊆ pre τ b)) : ℝ)
      ≤ ∑ q ∈ midExc C lab u,
          (((b - a).descFactorial 2 : ℕ) : ℝ) / (((Fintype.card α - a).descFactorial 2 : ℕ) : ℝ) *
            #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a = u)) := by
        apply sum_le_sum
        intro q hq
        simp only [midExc, exc, mem_filter] at hq
        exact mid_one hu.2 hq.1.2.1 hq.2 hab hb
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

/-! ## C8 inclusion -/

/-- **`η' ≤ h + e + ξ` (C8).** At a singleton pivot `v = X_b` with label `x`: every live site inside `v`
has its label in `v` or equal to `x`. Let `F' ⊆ C` be the cleaned family and call the other live sites
with label `x` deleted. A past that misses `F'` visits no live site, or a live site with label in `v`, or
a deleted site. -/
theorem miss_inclusion (C F' : Finset (Finset α)) (lab : Finset α → Option α) {lo b : ℕ} {v : Finset α}
    {x : α} (hsing : ∀ u ∈ C, u ⊆ v → ∀ y, lab u = some y → y ∈ v ∨ y = x) :
    #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
        pre τ b = v ∧ ∀ i ∈ Icc lo b, pre τ i ∉ F')) ≤
      #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
          pre τ b = v ∧ ∀ i ∈ Icc lo b, pre τ i ∉ C)) +
      #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
          pre τ b = v ∧ ∃ i ∈ Icc lo b, pre τ i ∈ C ∧ (lab (pre τ i) = none ∨
            ∃ y, lab (pre τ i) = some y ∧ y ∈ v))) +
      #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
          pre τ b = v ∧ ∃ i ∈ Icc lo b, pre τ i ∈ (C.filter (fun u => lab u = some x)) \ F')) := by
  refine (card_le_card ?_).trans ((card_union_le _ _).trans (add_le_add (card_union_le _ _) le_rfl))
  intro τ hτ
  simp only [mem_filter, mem_univ, true_and] at hτ
  obtain ⟨hv, hmiss⟩ := hτ
  simp only [mem_union, mem_filter, mem_univ, true_and, mem_sdiff]
  by_cases hlive : ∀ i ∈ Icc lo b, pre τ i ∉ C
  · left; left; exact ⟨hv, hlive⟩
  · push_neg at hlive
    obtain ⟨i, hi, hiC⟩ := hlive
    have hsub : pre τ i ⊆ v := hv ▸ pre_mono τ (mem_Icc.mp hi).2
    rcases hl : lab (pre τ i) with _ | y
    · left; right; exact ⟨hv, i, hi, hiC, Or.inl hl⟩
    · rcases hsing (pre τ i) hiC hsub y hl with hyv | hyx
      · left; right; exact ⟨hv, i, hi, hiC, Or.inr ⟨y, hl, hyv⟩⟩
      · right
        refine ⟨hv, i, hi, ⟨hiC, by rw [hl, hyx]⟩, hmiss i hi⟩

end PivotGlue

