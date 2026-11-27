import ClosureSystems.PivotPool

/-!
# Summing the one-site pivot bound over a level (C9, first part)

`PivotPool.pivot_gap` bounds, for one live site `w` at size `t`, the chance given `X_t = w` of a live height
in `[lo, a₀]`. Summing it against the law of `X_t` over the live sites of size `t` turns the averages over
`D = w ∖ X_b` back into expectations over the chain (`reverse_tower`). The per-label terms only charge
labels in `W(X_b)`, so (`level_gap`):

    #{X_t live, some live height in [lo, a₀]}
      ≤ 2 [(8d/t + εm) #{X_t live}
           + (16/(εm)) Σ_{X_t live} (K Σ_{x ∈ W(X_b)} (((R+|Js|)/|Js|) η'_x(X_b) + ξ_x(X_b)) + g(X_b))],

with `K = (d - 1 + s)/s`. Everything on the right is a function of `X_b` times the indicator that `X_t` is
live, which is the form the pivot bookkeeping (C9 items 1–5) works with.
-/

open Finset
open scoped Nat

namespace DyadSum

open ChainModel PivotInstance PivotCut PivotPool

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **Reverse tower.** -/
lemma reverse_tower (C : Finset (Finset α)) (Φ : Finset α → Finset α → ℝ) {b t : ℕ} (hbt : b ≤ t)
    (htm : t ≤ Fintype.card α) :
    ∑ w ∈ C.filter (fun w => #w = t),
        (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t = w)) : ℝ) *
          ((∑ D ∈ powersetCard (t - b) w, Φ w D) / ((t.choose (t - b) : ℕ) : ℝ)) =
      ∑ τ ∈ univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t ∈ C),
        Φ (pre τ t) (pre τ t \ pre τ b) := by
  have hmaps : ∀ τ ∈ univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t ∈ C),
      pre τ t ∈ C.filter (fun w => #w = t) := by
    intro τ hτ
    simp only [mem_filter, mem_univ, true_and] at hτ
    rw [mem_filter]; exact ⟨hτ, card_pre τ htm⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  apply sum_congr rfl
  intro w hw
  rw [mem_filter] at hw
  have hfil : (univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t ∈ C)).filter
      (fun τ => pre τ t = w) = univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t = w) := by
    rw [filter_filter]; apply filter_congr; intro τ _
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro h; exact ⟨h ▸ hw.1, h⟩
  rw [hfil]
  -- split the orderings with X_t = w by D = w ∖ X_b
  have hmaps2 : ∀ τ ∈ univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t = w),
      w \ pre τ b ∈ powersetCard (t - b) w := by
    intro τ hτ
    simp only [mem_filter, mem_univ, true_and] at hτ
    have hsub : pre τ b ⊆ w := hτ ▸ PoolChain.pre_mono τ hbt
    rw [mem_powersetCard]
    refine ⟨sdiff_subset, ?_⟩
    rw [card_sdiff_of_subset hsub, hw.2, card_pre τ (by omega)]
  have hrhs : ∑ τ ∈ univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t = w),
      Φ (pre τ t) (pre τ t \ pre τ b) =
      ∑ D ∈ powersetCard (t - b) w,
        (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = w \ D ∧ pre τ t = w)) : ℝ) *
          Φ w D := by
    rw [← sum_fiberwise_of_maps_to hmaps2]
    apply sum_congr rfl
    intro D hD
    have hD' := mem_powersetCard.mp hD
    have hset : (univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t = w)).filter
        (fun τ => w \ pre τ b = D) =
        univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = w \ D ∧ pre τ t = w) := by
      rw [filter_filter]; apply filter_congr; intro τ _
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨(fiber_eq htm hbt hD'.1 τ h1).mp h2, h1⟩
      · rintro ⟨h2, h1⟩; exact ⟨h1, (fiber_eq htm hbt hD'.1 τ h1).mpr h2⟩
    rw [hset, ← nsmul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro τ hτ
    simp only [mem_filter, mem_univ, true_and] at hτ
    rw [hτ.2, (fiber_eq htm hbt hD'.1 τ hτ.2).mpr hτ.1]
  rw [hrhs]
  -- each bridge count is #{X_t = w} / C(t, t - b)
  have hN : ∀ D ∈ powersetCard (t - b) w,
      (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = w \ D ∧ pre τ t = w)) : ℝ) =
        (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t = w)) : ℝ) /
          ((t.choose (t - b) : ℕ) : ℝ) := by
    intro D hD
    rw [bridge_card hw.2 hbt hD, level_count hw.2]
    have hc := Nat.choose_mul_factorial_mul_factorial (show t - b ≤ t by omega)
    rw [show t - (t - b) = b by omega] at hc
    have hc' : ((t.choose (t - b) : ℕ) : ℝ) * ((t - b)! : ℝ) * (b ! : ℝ) = (t ! : ℝ) := by
      exact_mod_cast hc
    have hcpos : (0 : ℝ) < ((t.choose (t - b) : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_pos (show t - b ≤ t by omega)
    push_cast
    rw [← hc']
    field_simp
  have hsumN : ∑ D ∈ powersetCard (t - b) w,
      (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = w \ D ∧ pre τ t = w)) : ℝ) *
        Φ w D =
      ∑ D ∈ powersetCard (t - b) w,
        (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t = w)) : ℝ) /
          ((t.choose (t - b) : ℕ) : ℝ) * Φ w D :=
    sum_congr rfl (fun D hD => by rw [hN D hD])
  rw [hsumN, ← mul_sum]
  ring

/-- **The one-site bound summed over a level.** -/
theorem level_gap (C : Finset (Finset α)) (lab : Finset α → Option α) {lo a₀ b s t R : ℕ}
    (hbt : b < t) (htm : t ≤ Fintype.card α) (hd : 3 ≤ t - b) (hs : 1 ≤ s) (hRa : R + a₀ ≤ b)
    (hhalf : t - lo ≤ 2 * (t - b)) (Js : Finset ℕ) (hJs : Js ⊆ Icc s R) (hJne : Js.Nonempty)
    (hP1 : ∀ w ∈ C, #w = t → ∀ u ∈ C, lo ≤ #u → #u ≤ a₀ → u ⊆ w →
      ∃ y, lab u = some y ∧ y ∈ w ∧ y ∉ u)
    {m ε : ℝ} (hm : 0 < m) (hε : 0 < ε) :
    (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
        pre τ t ∈ C ∧ ∃ a ∈ Icc lo a₀, pre τ a ∈ C)) : ℝ) ≤
      2 * ((8 * ((t - b : ℕ) / (t : ℝ)) + ε * m) *
          #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t ∈ C)) +
        16 / (ε * m) * ∑ τ ∈ univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t ∈ C),
          (((t - b - 1 + s : ℕ) / (s : ℝ)) * ∑ x ∈ W C lab (pre τ b),
              (((R + #Js : ℝ) / #Js) * (1 - pJ (clean (F C lab x) (pre τ b)) b 0 (pre τ b)) +
                pJ (F C lab x \ clean (F C lab x) (pre τ b)) b 0 (pre τ b)) +
            g C lab (pre τ b))) := by
  set K : ℝ := ((t - b - 1 + s : ℕ) / (s : ℝ)) with hK
  set Ct := C.filter (fun w => #w = t) with hCt
  set c := 16 / (ε * m) with hc
  have hc0 : 0 ≤ c := by positivity
  have hK0 : 0 ≤ K := by positivity
  -- per site
  have hsite : ∀ w ∈ Ct, (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
      pre τ t = w ∧ ∃ a ∈ Icc lo a₀, pre τ a ∈ C)) : ℝ) ≤
      (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t = w)) : ℝ) *
        (2 * (8 * ((t - b : ℕ) / (t : ℝ)) + ε * m + c *
          (K * ∑ x ∈ w, cutTerm (F C lab x) b t R Js w x +
            HyperPairs.ex (t - b) (fun D : Finset w => g C lab (w \ emb w D))))) := by
    intro w hw
    rw [mem_filter] at hw
    have hS : (0 : ℝ) < #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t = w)) := by
      rw [level_count hw.2]; push_cast; positivity
    have hpg := pivot_gap C lab hw.2 hbt hd hs hRa hhalf Js hJs hJne (hP1 w hw.1 hw.2) hm hε
    rw [div_le_iff₀ hS] at hpg
    linarith
  -- the left side splits over the live sites of size t
  have hmaps : ∀ τ ∈ univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
      pre τ t ∈ C ∧ ∃ a ∈ Icc lo a₀, pre τ a ∈ C), pre τ t ∈ Ct := by
    intro τ hτ
    simp only [mem_filter, mem_univ, true_and] at hτ
    rw [hCt, mem_filter]; exact ⟨hτ.1, card_pre τ htm⟩
  have hL : (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
      pre τ t ∈ C ∧ ∃ a ∈ Icc lo a₀, pre τ a ∈ C)) : ℝ) =
      ∑ w ∈ Ct, (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
        pre τ t = w ∧ ∃ a ∈ Icc lo a₀, pre τ a ∈ C)) : ℝ) := by
    rw [card_eq_sum_card_fiberwise hmaps]
    push_cast
    apply sum_congr rfl; intro w hw
    congr 1
    rw [filter_filter]; congr 1; apply filter_congr; intro τ _
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
    · rintro ⟨h3, h2⟩; exact ⟨⟨h3 ▸ (mem_filter.mp hw).1, h2⟩, h3⟩
  rw [hL]
  -- name the per-label term
  set term : α → Finset α → ℝ := fun x v =>
    ((R + #Js : ℝ) / #Js) * (1 - pJ (clean (F C lab x) v) b 0 v) +
      pJ (F C lab x \ clean (F C lab x) v) b 0 v with hterm
  have hterm0 : ∀ x v, 0 ≤ term x v := by
    intro x v
    have h1 := pJ_le_one (clean (F C lab x) v) b 0 v
    have h2 := pJ_nonneg (F C lab x \ clean (F C lab x) v) b 0 v
    have h3 : (0 : ℝ) ≤ (R + #Js : ℝ) / #Js := by positivity
    simp only [hterm]
    nlinarith
  set Φ1 : Finset α → Finset α → ℝ := fun w D =>
    ∑ x ∈ w, if x ∈ D ∧ ∃ u ∈ F C lab x, u ⊆ w \ D then term x (w \ D) else 0 with hΦ1
  set Φ2 : Finset α → Finset α → ℝ := fun w D => g C lab (w \ D) with hΦ2
  set N : Finset α → ℝ := fun w =>
    (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t = w)) : ℝ) with hN
  -- the three sums over sites
  have hS0 : ∑ w ∈ Ct, N w = (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t ∈ C)) : ℝ) := by
    have hmaps' : ∀ τ ∈ univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t ∈ C), pre τ t ∈ Ct := by
      intro τ hτ
      simp only [mem_filter, mem_univ, true_and] at hτ
      rw [hCt, mem_filter]; exact ⟨hτ, card_pre τ htm⟩
    rw [card_eq_sum_card_fiberwise hmaps']
    push_cast
    apply sum_congr rfl; intro w hw
    simp only [hN]
    congr 1
    rw [filter_filter]; congr 1; apply filter_congr; intro τ _
    constructor
    · intro h; exact ⟨h ▸ (mem_filter.mp hw).1, h⟩
    · rintro ⟨_, h⟩; exact h
  have hS1 : ∑ w ∈ Ct, N w * ∑ x ∈ w, cutTerm (F C lab x) b t R Js w x =
      ∑ τ ∈ univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t ∈ C),
        Φ1 (pre τ t) (pre τ t \ pre τ b) := by
    rw [← reverse_tower C Φ1 hbt.le htm]
    apply sum_congr rfl; intro w _
    simp only [hN, hΦ1]
    congr 1
    unfold cutTerm
    rw [← sum_div, sum_comm]
  have hS2 : ∑ w ∈ Ct, N w * HyperPairs.ex (t - b) (fun D : Finset w => g C lab (w \ emb w D)) =
      ∑ τ ∈ univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t ∈ C), g C lab (pre τ b) := by
    have h := reverse_tower C Φ2 hbt.le htm
    have hrw : ∀ τ ∈ univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t ∈ C),
        Φ2 (pre τ t) (pre τ t \ pre τ b) = g C lab (pre τ b) := by
      intro τ _
      simp only [hΦ2]
      rw [Finset.sdiff_sdiff_eq_self (PoolChain.pre_mono τ hbt.le)]
    rw [sum_congr rfl hrw] at h
    rw [← h]
    apply sum_congr rfl; intro w hw
    have hwt := (mem_filter.mp hw).2
    simp only [hN, hΦ2]
    congr 1
    unfold HyperPairs.ex
    rw [sum_lev_eq w (t - b) (fun D => g C lab (w \ D)), Fintype.card_coe, hwt]
  -- the per-label sum only charges labels in W(X_b)
  have hΦ1le : ∀ τ ∈ univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t ∈ C),
      Φ1 (pre τ t) (pre τ t \ pre τ b) ≤ ∑ x ∈ W C lab (pre τ b), term x (pre τ b) := by
    intro τ _
    have hsub : pre τ b ⊆ pre τ t := PoolChain.pre_mono τ hbt.le
    simp only [hΦ1]
    rw [Finset.sdiff_sdiff_eq_self hsub, ← sum_filter]
    apply sum_le_sum_of_subset_of_nonneg
    · intro x hx
      rw [mem_filter] at hx
      obtain ⟨_, hxD, u, hu, hub⟩ := hx
      unfold W
      rw [mem_filter]
      refine ⟨mem_univ _, (mem_sdiff.mp hxD).2, u, ?_⟩
      unfold F at hu
      rw [mem_filter] at hu
      exact ⟨hu.1, hub, hu.2⟩
    · intro x _ _; exact hterm0 x _
  calc ∑ w ∈ Ct, (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
        pre τ t = w ∧ ∃ a ∈ Icc lo a₀, pre τ a ∈ C)) : ℝ)
      ≤ ∑ w ∈ Ct, N w * (2 * (8 * ((t - b : ℕ) / (t : ℝ)) + ε * m + c *
          (K * ∑ x ∈ w, cutTerm (F C lab x) b t R Js w x +
            HyperPairs.ex (t - b) (fun D : Finset w => g C lab (w \ emb w D))))) := sum_le_sum hsite
    _ = 2 * ((8 * ((t - b : ℕ) / (t : ℝ)) + ε * m) * ∑ w ∈ Ct, N w +
          c * (K * ∑ w ∈ Ct, N w * ∑ x ∈ w, cutTerm (F C lab x) b t R Js w x +
            ∑ w ∈ Ct, N w * HyperPairs.ex (t - b) (fun D : Finset w => g C lab (w \ emb w D)))) := by
        have e : 2 * ((8 * ((t - b : ℕ) / (t : ℝ)) + ε * m) * ∑ w ∈ Ct, N w +
            c * (K * ∑ w ∈ Ct, N w * ∑ x ∈ w, cutTerm (F C lab x) b t R Js w x +
              ∑ w ∈ Ct, N w * HyperPairs.ex (t - b) (fun D : Finset w => g C lab (w \ emb w D)))) =
            2 * (8 * ((t - b : ℕ) / (t : ℝ)) + ε * m) * ∑ w ∈ Ct, N w +
            2 * c * K * ∑ w ∈ Ct, N w * ∑ x ∈ w, cutTerm (F C lab x) b t R Js w x +
            2 * c * ∑ w ∈ Ct, N w * HyperPairs.ex (t - b) (fun D : Finset w => g C lab (w \ emb w D)) := by
          ring
        rw [e, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
        apply sum_congr rfl; intro w _; ring
    _ = 2 * ((8 * ((t - b : ℕ) / (t : ℝ)) + ε * m) *
          #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t ∈ C)) +
          c * (K * ∑ τ ∈ univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t ∈ C),
              Φ1 (pre τ t) (pre τ t \ pre τ b) +
            ∑ τ ∈ univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t ∈ C), g C lab (pre τ b))) := by
        rw [hS0, hS1, hS2]
    _ ≤ 2 * ((8 * ((t - b : ℕ) / (t : ℝ)) + ε * m) *
          #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t ∈ C)) +
          c * (K * ∑ τ ∈ univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t ∈ C),
              ∑ x ∈ W C lab (pre τ b), term x (pre τ b) +
            ∑ τ ∈ univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t ∈ C), g C lab (pre τ b))) := by
        have := sum_le_sum hΦ1le
        have h2 := mul_le_mul_of_nonneg_left this hK0
        have h3 := mul_le_mul_of_nonneg_left (add_le_add_right h2
          (∑ τ ∈ univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t ∈ C), g C lab (pre τ b))) hc0
        linarith
    _ = _ := by
        congr 2
        rw [mul_sum, ← sum_add_distrib]

end DyadSum

