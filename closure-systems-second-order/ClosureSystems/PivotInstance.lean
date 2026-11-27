import ClosureSystems.PoolChain
import ClosureSystems.HypergeometricPairs

/-!
# The pivot inequality on the chain model (C5–C6 instantiation)

Steps C5 and C6 of Proposition V (notes/one_log_blueprint.md), with the pool's bits made explicit. Fix a
site `w` of size `t` and a height `b ≤ t`, and put `d = t - b`. Given `X_t = w`, the missing set
`D = w ∖ X_b` is a uniform `d`-subset of `w`. For bits `ψ_x` (functions of the whole chain with values in
`[0,1]`), put

    f_x(D) = E[ψ_x | X_b = w ∖ D, X_t = w]   for x ∈ D,   f_x(D) = 0 otherwise   (`fx`).

* `tower`: `Σ_{X_t = w} Σ_{x ∈ w ∖ X_b} ψ_x = (#{X_t = w}/C(t,d)) Σ_x Σ_D f_x(D)`.
* `pivot_event` (C5): if an event `E` forces `Σ_{x ∈ w ∖ X_b} ψ_x ≥ 1` whenever `X_t = w`, then
  `P(E | X_t = w) ≤ min(1, Σ_x E_D f_x(D))`, the left side of the pivot inequality.
* `pivot_chain` (C5 + C6): if moreover `Σ_{x ∈ w ∖ X_b} ψ_x ≤ 1 + g(X_b)` with `g ≥ 0`, then for
  `3 ≤ d` and all `m, ε > 0`,

      P(E | X_t = w) ≤ 8 d/t + ε m + (16/(ε m)) (Σ_x e_x (1 - e_x/(d/t)) + E_D g(w ∖ D)),

  with `e_x = E_D f_x(D)`. This is `HyperPairs.pivot_young` moved onto the ground `w`.

In the proof, `ψ_x = Y_x` (the past of `v = X_b` visits a live site with label `x` at deletion size
`≥ J`), `E` is the event of C4, and `g(v) = 1_{|W(v)| ≥ 2} |W(v)|`; the hypotheses are that the event of C4
forces `Y_{x(u)} = 1`, and that `Σ_{x ∈ D} Y_x ≤ |W(v)|`.
-/

open Finset
open scoped Nat

namespace PivotInstance

open ChainModel

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ## Moving statements about uniform subsets onto a finite set -/

/-- Subsets of `↥w` as subsets of `α`. -/
def emb (w : Finset α) (D : Finset w) : Finset α := D.map (Function.Embedding.subtype _)

lemma emb_subset (w : Finset α) (D : Finset w) : emb w D ⊆ w := by
  intro x hx
  unfold emb at hx
  rw [mem_map] at hx
  obtain ⟨y, _, rfl⟩ := hx
  exact y.2

lemma mem_emb (w : Finset α) (D : Finset w) (x : w) : (x : α) ∈ emb w D ↔ x ∈ D := by
  unfold emb
  exact mem_map' (Function.Embedding.subtype _)

lemma sum_lev_eq (w : Finset α) (d : ℕ) (F : Finset α → ℝ) :
    ∑ D ∈ HyperPairs.lev w d, F (emb w D) = ∑ D ∈ powersetCard d w, F D := by
  unfold HyperPairs.lev emb
  conv_rhs => rw [← attach_map_val (s := w), powersetCard_map, sum_map]
  rw [univ_eq_attach]
  rfl

/-! ## The conditional bits -/

/-- `f_x(D) = E[ψ_x | X_b = w ∖ D, X_t = w]` for `x ∈ D`, and `0` otherwise. -/
noncomputable def fx (ψ : α → (ℕ → Finset α) → ℝ) (b t : ℕ) (w : Finset α) (x : α)
    (D : Finset α) : ℝ :=
  if x ∈ D then
    (∑ τ ∈ univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = w \ D ∧ pre τ t = w),
        ψ x (pre τ)) /
      (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = w \ D ∧ pre τ t = w)) : ℝ)
  else 0

lemma bridge_card {b t : ℕ} {w D : Finset α} (hw : #w = t) (hbt : b ≤ t)
    (hD : D ∈ powersetCard (t - b) w) :
    #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = w \ D ∧ pre τ t = w)) =
      b ! * (t - b)! * (Fintype.card α - t)! := by
  rw [mem_powersetCard] at hD
  have hc : #(w \ D) = b := by rw [card_sdiff_of_subset hD.1, hw, hD.2]; omega
  rw [pair_count sdiff_subset hc hw]

lemma fiber_eq {b t : ℕ} {w D : Finset α} (htm : t ≤ Fintype.card α) (hbt : b ≤ t) (hDw : D ⊆ w)
    (τ : α ≃ Fin (Fintype.card α)) (hτ : pre τ t = w) : w \ pre τ b = D ↔ pre τ b = w \ D := by
  have hsub : pre τ b ⊆ w := hτ ▸ PoolChain.pre_mono τ hbt
  constructor
  · intro h; rw [← h, Finset.sdiff_sdiff_eq_self hsub]
  · intro h; rw [h, Finset.sdiff_sdiff_eq_self hDw]

/-- **Tower property.** -/
lemma tower (ψ : α → (ℕ → Finset α) → ℝ) {b t : ℕ} {w : Finset α} (hw : #w = t) (hbt : b ≤ t) :
    ∑ τ ∈ univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t = w),
        ∑ x ∈ w \ pre τ b, ψ x (pre τ) =
      (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t = w)) : ℝ) /
          ((t.choose (t - b) : ℕ) : ℝ) *
        ∑ x ∈ w, ∑ D ∈ powersetCard (t - b) w, fx ψ b t w x D := by
  have htm : t ≤ Fintype.card α := hw ▸ card_le_univ w
  set N : ℕ := b ! * (t - b)! * (Fintype.card α - t)! with hN
  have hNpos : (0 : ℝ) < N := by rw [hN]; positivity
  have hmaps : ∀ τ ∈ univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t = w),
      w \ pre τ b ∈ powersetCard (t - b) w := by
    intro τ hτ
    simp only [mem_filter, mem_univ, true_and] at hτ
    have hsub : pre τ b ⊆ w := hτ ▸ PoolChain.pre_mono τ hbt
    rw [mem_powersetCard]
    refine ⟨sdiff_subset, ?_⟩
    rw [card_sdiff_of_subset hsub, hw, card_pre τ (by omega)]
  rw [← sum_fiberwise_of_maps_to hmaps]
  -- each fiber
  have hfib : ∀ D ∈ powersetCard (t - b) w,
      ∑ τ ∈ (univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t = w)).filter
          (fun τ => w \ pre τ b = D), ∑ x ∈ w \ pre τ b, ψ x (pre τ) =
        (N : ℝ) * ∑ x ∈ w, fx ψ b t w x D := by
    intro D hD
    have hD' := mem_powersetCard.mp hD
    have hset : (univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t = w)).filter
        (fun τ => w \ pre τ b = D) =
        univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = w \ D ∧ pre τ t = w) := by
      rw [filter_filter]; apply filter_congr; intro τ _
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨(fiber_eq htm hbt hD'.1 τ h1).mp h2, h1⟩
      · rintro ⟨h2, h1⟩; exact ⟨h1, (fiber_eq htm hbt hD'.1 τ h1).mpr h2⟩
    rw [hset]
    have hinner : ∀ τ ∈ univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
        pre τ b = w \ D ∧ pre τ t = w), ∑ x ∈ w \ pre τ b, ψ x (pre τ) = ∑ x ∈ D, ψ x (pre τ) := by
      intro τ hτ
      simp only [mem_filter, mem_univ, true_and] at hτ
      rw [(fiber_eq htm hbt hD'.1 τ hτ.2).mpr hτ.1]
    rw [sum_congr rfl hinner, sum_comm]
    have hcard := bridge_card hw hbt hD
    rw [← hN] at hcard
    have hD_sum : ∑ x ∈ w, fx ψ b t w x D = ∑ x ∈ D, fx ψ b t w x D := by
      symm
      apply sum_subset hD'.1
      intro x _ hx
      unfold fx; rw [if_neg hx]
    rw [hD_sum, mul_sum]
    apply sum_congr rfl
    intro x hx
    unfold fx
    rw [if_pos hx, hcard]
    field_simp
  rw [sum_congr rfl hfib, ← mul_sum, sum_comm]
  congr 1
  rw [level_count hw]
  have hc := Nat.choose_mul_factorial_mul_factorial (show t - b ≤ t by omega)
  rw [show t - (t - b) = b by omega] at hc
  have hc' : ((t.choose (t - b) : ℕ) : ℝ) * ((t - b)! : ℝ) * (b ! : ℝ) = (t ! : ℝ) := by
    exact_mod_cast hc
  have hcpos : (0 : ℝ) < ((t.choose (t - b) : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (show t - b ≤ t by omega)
  rw [hN]
  push_cast
  rw [← hc']
  field_simp

/-! ## C5 and C6 -/

/-- The bits on the ground `↥w`. -/
noncomputable def fw (ψ : α → (ℕ → Finset α) → ℝ) (b t : ℕ) (w : Finset α) (x : w) (D : Finset w) :
    ℝ := fx ψ b t w x (emb w D)

lemma ex_fw (ψ : α → (ℕ → Finset α) → ℝ) {b t : ℕ} {w : Finset α} (hw : #w = t) (x : w) :
    HyperPairs.ex (t - b) (fw ψ b t w x) =
      (∑ D ∈ powersetCard (t - b) w, fx ψ b t w x D) / ((t.choose (t - b) : ℕ) : ℝ) := by
  unfold HyperPairs.ex fw
  rw [sum_lev_eq w (t - b) (fun D => fx ψ b t w x D), Fintype.card_coe, hw]

/-- **The event of C4 under the union bound (C5).** -/
theorem pivot_event (ψ : α → (ℕ → Finset α) → ℝ) (E : (ℕ → Finset α) → Prop) [DecidablePred E]
    {b t : ℕ} {w : Finset α} (hw : #w = t) (hbt : b ≤ t) (hψ0 : ∀ x f, 0 ≤ ψ x f)
    (hE : ∀ τ : α ≃ Fin (Fintype.card α), pre τ t = w → E (pre τ) →
      1 ≤ ∑ x ∈ w \ pre τ b, ψ x (pre τ)) :
    (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t = w ∧ E (pre τ))) : ℝ) /
        #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t = w)) ≤
      min 1 (∑ x : w, HyperPairs.ex (t - b) (fw ψ b t w x)) := by
  have hS : (0 : ℝ) < #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t = w)) := by
    rw [level_count hw]; push_cast; positivity
  have hsub : univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t = w ∧ E (pre τ)) ⊆
      univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t = w) := by
    intro τ hτ; simp only [mem_filter, mem_univ, true_and] at hτ ⊢; exact hτ.1
  apply le_min
  · rw [div_le_one hS]; exact_mod_cast card_le_card hsub
  · -- the union bound and the tower property
    have hcount : (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t = w ∧ E (pre τ))) : ℝ) ≤
        ∑ τ ∈ univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t = w),
          ∑ x ∈ w \ pre τ b, ψ x (pre τ) := by
      calc (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t = w ∧ E (pre τ))) : ℝ)
          = ∑ τ ∈ univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t = w ∧ E (pre τ)),
              (1 : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
        _ ≤ ∑ τ ∈ univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t = w ∧ E (pre τ)),
              ∑ x ∈ w \ pre τ b, ψ x (pre τ) := by
            apply sum_le_sum; intro τ hτ
            simp only [mem_filter, mem_univ, true_and] at hτ
            exact hE τ hτ.1 hτ.2
        _ ≤ ∑ τ ∈ univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t = w),
              ∑ x ∈ w \ pre τ b, ψ x (pre τ) := by
            apply sum_le_sum_of_subset_of_nonneg hsub
            intro τ _ _; exact sum_nonneg (fun x _ => hψ0 x _)
    rw [tower ψ hw hbt] at hcount
    rw [div_le_iff₀ hS]
    have hsumx : ∑ x : w, HyperPairs.ex (t - b) (fw ψ b t w x) =
        (∑ x ∈ w, ∑ D ∈ powersetCard (t - b) w, fx ψ b t w x D) / ((t.choose (t - b) : ℕ) : ℝ) := by
      rw [sum_div]
      rw [← sum_coe_sort w (fun x => (∑ D ∈ powersetCard (t - b) w, fx ψ b t w x D) /
        ((t.choose (t - b) : ℕ) : ℝ))]
      apply sum_congr rfl; intro x _
      exact ex_fw ψ hw x
    rw [hsumx]
    calc (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t = w ∧ E (pre τ))) : ℝ)
        ≤ _ := hcount
      _ = _ := by ring

/-- **The pivot inequality on the chain model (C5 + C6).** -/
theorem pivot_chain (ψ : α → (ℕ → Finset α) → ℝ) (E : (ℕ → Finset α) → Prop) [DecidablePred E]
    (g : Finset α → ℝ) {b t : ℕ} {w : Finset α} (hw : #w = t) (hbt : b ≤ t) (hd : 3 ≤ t - b)
    (hψ0 : ∀ x f, 0 ≤ ψ x f) (hψ1 : ∀ x f, ψ x f ≤ 1) (hg : ∀ v, 0 ≤ g v)
    (hE : ∀ τ : α ≃ Fin (Fintype.card α), pre τ t = w → E (pre τ) →
      1 ≤ ∑ x ∈ w \ pre τ b, ψ x (pre τ))
    (hsum : ∀ τ : α ≃ Fin (Fintype.card α), pre τ t = w →
      ∑ x ∈ w \ pre τ b, ψ x (pre τ) ≤ 1 + g (pre τ b))
    {m ε : ℝ} (hm : 0 < m) (hε : 0 < ε) :
    (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t = w ∧ E (pre τ))) : ℝ) /
        #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t = w)) ≤
      8 * ((t - b : ℕ) / (t : ℝ)) + ε * m + 16 / (ε * m) *
        (∑ x : w, HyperPairs.ex (t - b) (fw ψ b t w x) *
            (1 - HyperPairs.ex (t - b) (fw ψ b t w x) / ((t - b : ℕ) / (t : ℝ))) +
          HyperPairs.ex (t - b) (fun D : Finset w => g (w \ emb w D))) := by
  have htm : t ≤ Fintype.card α := hw ▸ card_le_univ w
  have hcard : Fintype.card w = t := by rw [Fintype.card_coe, hw]
  refine (pivot_event ψ E hw hbt hψ0 hE).trans ?_
  have hpy := HyperPairs.pivot_young (α := w) (d := t - b) hd (by rw [hcard]; omega)
    (fw ψ b t w) (fun D => g (w \ emb w D)) ?_ ?_ ?_ ?_ (fun D _ => hg _) hm hε
  · rw [hcard] at hpy; exact hpy
  · -- 0 ≤ f
    intro x D _
    unfold fw fx
    split_ifs
    · apply div_nonneg (sum_nonneg (fun τ _ => hψ0 _ _)) (Nat.cast_nonneg _)
    · exact le_refl 0
  · -- f ≤ 1
    intro x D _
    unfold fw fx
    split_ifs
    · apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
      calc ∑ τ ∈ univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
              pre τ b = w \ emb w D ∧ pre τ t = w), ψ (x : α) (pre τ)
          ≤ ∑ τ ∈ univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
              pre τ b = w \ emb w D ∧ pre τ t = w), (1 : ℝ) := sum_le_sum (fun τ _ => hψ1 _ _)
        _ = _ := by rw [sum_const, nsmul_eq_mul, mul_one]
    · norm_num
  · -- f vanishes off D
    intro x D _ hx
    unfold fw fx
    rw [if_neg (by rw [mem_emb]; exact hx)]
  · -- Σ_x f_x(D) ≤ 1 + g(w ∖ D)
    intro D hD
    have hDw := emb_subset w D
    have hDc : emb w D ∈ powersetCard (t - b) w := by
      rw [mem_powersetCard]
      refine ⟨hDw, ?_⟩
      have := (mem_powersetCard.mp hD).2
      unfold emb; rw [card_map]; exact this
    have hNpos : (0 : ℝ) < #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
        pre τ b = w \ emb w D ∧ pre τ t = w)) := by
      rw [bridge_card hw hbt hDc]; push_cast; positivity
    unfold fw
    rw [sum_coe_sort w (fun x => fx ψ b t w x (emb w D))]
    have hD_sum : ∑ x ∈ w, fx ψ b t w x (emb w D) = ∑ x ∈ emb w D, fx ψ b t w x (emb w D) := by
      symm
      apply sum_subset hDw
      intro x _ hx
      unfold fx; rw [if_neg hx]
    rw [hD_sum]
    have hval : ∀ x ∈ emb w D, fx ψ b t w x (emb w D) =
        (∑ τ ∈ univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
          pre τ b = w \ emb w D ∧ pre τ t = w), ψ x (pre τ)) /
        (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
          pre τ b = w \ emb w D ∧ pre τ t = w)) : ℝ) := by
      intro x hx; unfold fx; rw [if_pos hx]
    rw [sum_congr rfl hval, ← sum_div, sum_comm, div_le_iff₀ hNpos]
    calc ∑ τ ∈ univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
            pre τ b = w \ emb w D ∧ pre τ t = w), ∑ x ∈ emb w D, ψ x (pre τ)
        ≤ ∑ τ ∈ univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
            pre τ b = w \ emb w D ∧ pre τ t = w), (1 + g (w \ emb w D)) := by
          apply sum_le_sum; intro τ hτ
          simp only [mem_filter, mem_univ, true_and] at hτ
          have h := hsum τ hτ.2
          rw [(fiber_eq htm hbt hDw τ hτ.2).mpr hτ.1, hτ.1] at h
          exact h
      _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

end PivotInstance

