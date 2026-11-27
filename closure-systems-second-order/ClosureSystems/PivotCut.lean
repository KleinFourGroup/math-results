import ClosureSystems.PivotStar
import ClosureSystems.CutOnChain

/-!
# Random cuts at the pivot on the chain model (C8 instantiation)

Step C8 of Proposition V (notes/one_log_blueprint.md), joined to C5–C7 (Research/PivotStar.lean).

For a family `F` of sites (in the proof: the live sites with label `x`) and a cut level `J`, the bit
`Y^J` (`bit F b J`) records that the past of `X_b` visits `F` at deletion size `≥ J`, i.e. at a height
`≤ b - J`. Write `p_J(v) = P(Y^J | X_b = v)` (`pJ`).

* `fx_markov`: for bits that depend only on the past of `X_b`, `E[ψ | X_b = v, X_t = w] = E[ψ | X_b = v]`
  (the weighted Markov property); so `f^J_x(D) = p_J(w ∖ D)` (`fx_bit`).
* `clean F v`: the maximal members of `F` inside `v`, an antichain (`clean_antichain`).
* `cut_pivot` (C8 at one site): for cut levels `Js ⊆ [1, R]`, `R ≤ b = |v|`,
  `Σ_{J ∈ Js} p_J(1 - p_J) ≤ (R + |Js|) η'(v) + |Js| ξ(v)`, with `η'(v)` the chance that the past of `v`
  misses `clean F v` and `ξ(v)` the chance that it visits a deleted member `F ∖ clean F v`.
* `pivot_cut` (C5–C8 at one site `w`): averaging the bound of `PivotStar.pivot_star` over `J ∈ Js ⊆ [s, R]`,

      P(E | X_t = w) ≤ 8d/t + εm + (16/(εm)) (((d-1+s)/s) Σ_x E_D[1_{x∈W(w∖D)} (((R+|Js|)/|Js|) η'_x + ξ_x)(w∖D)] + E_D g).

  Only labels in `W(v)` are charged: for any other `x ∈ D` no live site with label `x` lies inside `v`, so
  `p_J(v) = 0` (`pJ_zero`).
-/

open Finset
open scoped Nat

namespace PivotCut

open ChainModel PivotInstance PivotStar

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ## Bits of the past and the Markov property -/

/-- `Y^J`: the past of `X_b` visits `F` at deletion size `≥ J`. -/
noncomputable def bit (F : Finset (Finset α)) (b J : ℕ) (f : ℕ → Finset α) : ℝ :=
  if ∃ k ∈ Icc J b, f (b - k) ∈ F then 1 else 0

/-- `p_J(v) = P(Y^J | X_b = v)`. -/
noncomputable def pJ (F : Finset (Finset α)) (b J : ℕ) (v : Finset α) : ℝ :=
  (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
      pre τ b = v ∧ ∃ k ∈ Icc J b, pre τ (b - k) ∈ F)) : ℝ) /
    #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v))

lemma bit_dep (F : Finset (Finset α)) {b J c : ℕ} (hJ : b - J ≤ c) (f g : ℕ → Finset α)
    (hfg : ∀ i, i ≤ c → f i = g i) : bit F b J f = bit F b J g := by
  unfold bit
  have : (∃ k ∈ Icc J b, f (b - k) ∈ F) ↔ (∃ k ∈ Icc J b, g (b - k) ∈ F) := by
    constructor
    · rintro ⟨k, hk, h⟩; refine ⟨k, hk, ?_⟩; rw [← hfg _ (by have := (mem_Icc.mp hk).1; omega)]; exact h
    · rintro ⟨k, hk, h⟩; refine ⟨k, hk, ?_⟩; rw [hfg _ (by have := (mem_Icc.mp hk).1; omega)]; exact h
  simp only [this]

lemma pJ_nonneg (F : Finset (Finset α)) (b J : ℕ) (v : Finset α) : 0 ≤ pJ F b J v :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

lemma pJ_le_one (F : Finset (Finset α)) (b J : ℕ) (v : Finset α) : pJ F b J v ≤ 1 := by
  unfold pJ
  apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro τ hτ
  simp only [mem_filter, mem_univ, true_and] at hτ ⊢
  exact hτ.1

lemma pJ_zero (F : Finset (Finset α)) (b J : ℕ) {v : Finset α} (h : ∀ u ∈ F, ¬ u ⊆ v) :
    pJ F b J v = 0 := by
  unfold pJ
  have : univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
      pre τ b = v ∧ ∃ k ∈ Icc J b, pre τ (b - k) ∈ F) = ∅ := by
    rw [filter_eq_empty_iff]
    rintro τ _ ⟨hv, k, _, hk⟩
    exact h _ hk (hv ▸ PoolChain.pre_mono τ (Nat.sub_le b k))
  rw [this, card_empty, Nat.cast_zero, zero_div]

/-- **Dropping the future (weighted Markov property).** -/
lemma fx_markov (ψ : (ℕ → Finset α) → ℝ) {b t : ℕ} {v w : Finset α} (hb : b ≤ t)
    (hψ : ∀ f g : ℕ → Finset α, (∀ i, i ≤ b → f i = g i) → ψ f = ψ g)
    (hN : 0 < #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v ∧ pre τ t = w)))
    (hV : 0 < #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v))) :
    (∑ τ ∈ univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v ∧ pre τ t = w), ψ (pre τ)) /
        (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v ∧ pre τ t = w)) : ℝ) =
      (∑ τ ∈ univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v), ψ (pre τ)) /
        (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v)) : ℝ) := by
  have hm := PoolChain.markov_sum (a := b) (v := v) ψ (fun f => if f t = w then (1 : ℝ) else 0) hψ
    (fun f g hfg => by simp only [hfg t hb])
  have hset : univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v ∧ pre τ t = w) =
      (univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v)).filter
        (fun τ => pre τ t = w) := by rw [filter_filter]
  have e1 : ∑ τ ∈ univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v),
      ψ (pre τ) * (if pre τ t = w then (1 : ℝ) else 0) =
      ∑ τ ∈ univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v ∧ pre τ t = w), ψ (pre τ) := by
    rw [hset, sum_filter (p := fun τ => pre τ t = w)]
    apply sum_congr rfl; intro τ _
    split_ifs <;> simp
  have e2 : ∑ τ ∈ univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v),
      (if pre τ t = w then (1 : ℝ) else 0) =
      (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v ∧ pre τ t = w)) : ℝ) := by
    rw [hset, sum_boole]
  rw [e1, e2] at hm
  have hNR : (0 : ℝ) < #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
      pre τ b = v ∧ pre τ t = w)) := by exact_mod_cast hN
  have hVR : (0 : ℝ) < #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v)) := by
    exact_mod_cast hV
  rw [div_eq_div_iff hNR.ne' hVR.ne']
  linarith

/-- **The pivot bit is a hit probability.** For `x ∈ D`, `f^J_x(D) = p_J(w ∖ D)`. -/
lemma fx_bit (F : α → Finset (Finset α)) {b t J : ℕ} {w D : Finset α} {x : α} (hw : #w = t)
    (hbt : b ≤ t) (hD : D ∈ powersetCard (t - b) w) (hx : x ∈ D) :
    fx (fun y => bit (F y) b J) b t w x D = pJ (F x) b J (w \ D) := by
  have hD' := mem_powersetCard.mp hD
  have hv : #(w \ D) = b := by rw [card_sdiff_of_subset hD'.1, hw, hD'.2]; omega
  have hN : 0 < #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
      pre τ b = w \ D ∧ pre τ t = w)) := by
    rw [bridge_card hw hbt hD]; positivity
  have hV : 0 < #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = w \ D)) := by
    rw [level_count hv]; positivity
  unfold fx
  rw [if_pos hx, fx_markov (bit (F x) b J) hbt (fun f g hfg => bit_dep (F x) (by omega) f g hfg) hN hV]
  unfold pJ
  congr 1
  unfold bit
  rw [← sum_filter, filter_filter, sum_const, nsmul_eq_mul, mul_one]

/-! ## The cleaned antichain and C8 at one site -/

/-- The maximal members of `F` inside `v`. -/
def clean (F : Finset (Finset α)) (v : Finset α) : Finset (Finset α) :=
  (F.filter (· ⊆ v)).filter (fun u => ∀ q ∈ F, u ⊂ q → ¬ q ⊆ v)

lemma clean_subset (F : Finset (Finset α)) (v : Finset α) : clean F v ⊆ F := by
  intro u hu; unfold clean at hu; exact (mem_filter.mp (mem_filter.mp hu).1).1

lemma clean_antichain (F : Finset (Finset α)) (v : Finset α) :
    IsAntichain (· ⊆ ·) (clean F v : Set (Finset α)) := by
  intro u hu u' hu' hne hsub
  simp only [mem_coe, clean, mem_filter] at hu hu'
  exact hu.2 u' hu'.1.1 (ssubset_of_subset_of_ne hsub hne) hu'.1.2

/-- **C8 at one site.** -/
theorem cut_pivot (F : Finset (Finset α)) {b R : ℕ} {v : Finset α} (hv : #v = b) (hRb : R ≤ b)
    (Js : Finset ℕ) (hJs : Js ⊆ Icc 1 R) :
    ∑ J ∈ Js, pJ F b J v * (1 - pJ F b J v) ≤
      (R + #Js) * (1 - pJ (clean F v) b 0 v) + #Js * pJ (F \ clean F v) b 0 v := by
  have hcut := CutOnChain.cut_on_chain hv (clean F v) (clean_antichain F v) hRb Js hJs
  have hV : (0 : ℝ) < #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v)) := by
    rw [level_count hv]; push_cast; positivity
  -- each bit changes only on a visit to a deleted member
  have hcmp : ∀ J ∈ Js, pJ F b J v * (1 - pJ F b J v) ≤
      pJ (clean F v) b J v * (1 - pJ (clean F v) b J v) + pJ (F \ clean F v) b 0 v := by
    intro J _
    apply CutOnChain.var_compare (pJ_nonneg _ _ _ _) (pJ_le_one _ _ _ _) (pJ_nonneg _ _ _ _)
      (pJ_le_one _ _ _ _)
    have hle : pJ (clean F v) b J v ≤ pJ F b J v := by
      unfold pJ
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      apply Nat.cast_le.mpr; apply card_le_card
      intro τ hτ
      simp only [mem_filter, mem_univ, true_and] at hτ ⊢
      obtain ⟨h1, k, hk, hkF⟩ := hτ
      exact ⟨h1, k, hk, clean_subset F v hkF⟩
    have hgap : pJ F b J v ≤ pJ (clean F v) b J v + pJ (F \ clean F v) b 0 v := by
      unfold pJ
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      have hsub : univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
          pre τ b = v ∧ ∃ k ∈ Icc J b, pre τ (b - k) ∈ F) ⊆
          univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
            pre τ b = v ∧ ∃ k ∈ Icc J b, pre τ (b - k) ∈ clean F v) ∪
          univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
            pre τ b = v ∧ ∃ k ∈ Icc 0 b, pre τ (b - k) ∈ F \ clean F v) := by
        intro τ hτ
        simp only [mem_filter, mem_univ, true_and, mem_union] at hτ ⊢
        obtain ⟨h1, k, hk, hkF⟩ := hτ
        by_cases hc : pre τ (b - k) ∈ clean F v
        · left; exact ⟨h1, k, hk, hc⟩
        · right
          exact ⟨h1, k, mem_Icc.mpr ⟨Nat.zero_le _, (mem_Icc.mp hk).2⟩, mem_sdiff.mpr ⟨hkF, hc⟩⟩
      have := (card_le_card hsub).trans (card_union_le _ _)
      exact_mod_cast this
    rw [abs_le]; constructor <;> linarith
  calc ∑ J ∈ Js, pJ F b J v * (1 - pJ F b J v)
      ≤ ∑ J ∈ Js, (pJ (clean F v) b J v * (1 - pJ (clean F v) b J v) + pJ (F \ clean F v) b 0 v) :=
        sum_le_sum hcmp
    _ = ∑ J ∈ Js, pJ (clean F v) b J v * (1 - pJ (clean F v) b J v) +
          #Js * pJ (F \ clean F v) b 0 v := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul]
    _ ≤ (R + #Js) * (1 - pJ (clean F v) b 0 v) + #Js * pJ (F \ clean F v) b 0 v := by
        apply add_le_add _ le_rfl
        unfold pJ
        exact hcut

/-! ## C5–C8 at one site -/

/-- The per-label bound after C8: `E_D[1_{x ∈ W(w ∖ D)} (((R + |Js|)/|Js|) η'_x + ξ_x)(w ∖ D)]`, where
`x ∈ W(v)` means `x ∉ v` and some member of `F` (a live site with label `x`) lies inside `v`. -/
noncomputable def cutTerm (F : Finset (Finset α)) (b t R : ℕ) (Js : Finset ℕ) (w : Finset α) (x : α) :
    ℝ :=
  (∑ D ∈ powersetCard (t - b) w, if x ∈ D ∧ ∃ u ∈ F, u ⊆ w \ D then
      ((R + #Js : ℝ) / #Js) * (1 - pJ (clean F (w \ D)) b 0 (w \ D)) +
        pJ (F \ clean F (w \ D)) b 0 (w \ D) else 0) / ((t.choose (t - b) : ℕ) : ℝ)

/-- **The pivot bound through C8 (C5–C8 at one site `w`).** -/
theorem pivot_cut (F : α → Finset (Finset α)) (E : (ℕ → Finset α) → Prop) [DecidablePred E]
    (g : Finset α → ℝ) {b s t R : ℕ} {w : Finset α} (hw : #w = t) (hbt : b ≤ t) (hd : 3 ≤ t - b)
    (hs : 1 ≤ s) (hRb : R ≤ b) (Js : Finset ℕ) (hJs : Js ⊆ Icc s R) (hJne : Js.Nonempty)
    (hg : ∀ v, 0 ≤ g v)
    (hE : ∀ J ∈ Js, ∀ τ : α ≃ Fin (Fintype.card α), pre τ t = w → E (pre τ) →
      1 ≤ ∑ x ∈ w \ pre τ b, bit (F x) b J (pre τ))
    (hsum : ∀ J ∈ Js, ∀ τ : α ≃ Fin (Fintype.card α), pre τ t = w →
      ∑ x ∈ w \ pre τ b, bit (F x) b J (pre τ) ≤ 1 + g (pre τ b))
    {m ε : ℝ} (hm : 0 < m) (hε : 0 < ε) :
    (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t = w ∧ E (pre τ))) : ℝ) /
        #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t = w)) ≤
      8 * ((t - b : ℕ) / (t : ℝ)) + ε * m + 16 / (ε * m) *
        (((t - b - 1 + s : ℕ) / (s : ℝ)) * ∑ x ∈ w, cutTerm (F x) b t R Js w x +
          HyperPairs.ex (t - b) (fun D : Finset w => g (w \ emb w D))) := by
  have hsb : s ≤ b := by
    obtain ⟨J, hJ⟩ := hJne
    have := mem_Icc.mp (hJs hJ); omega
  set P := (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t = w ∧ E (pre τ))) : ℝ) /
    #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t = w)) with hP
  set K : ℝ := ((t - b - 1 + s : ℕ) / (s : ℝ)) with hK
  set B : ℝ := HyperPairs.ex (t - b) (fun D : Finset w => g (w \ emb w D)) with hB
  set Q : ℕ → α → ℝ := fun J x => (∑ D ∈ powersetCard (t - b) w,
    fx (fun y => bit (F y) b J) b t w x D * (1 - fx (fun y => bit (F y) b J) b t w x D)) /
      ((t.choose (t - b) : ℕ) : ℝ) with hQ
  have hJpos : (0 : ℝ) < #Js := by exact_mod_cast hJne.card_pos
  have hc : 16 / (ε * m) ≥ 0 := by positivity
  -- the bound for each cut level
  have hper : ∀ J ∈ Js, P ≤ 8 * ((t - b : ℕ) / (t : ℝ)) + ε * m + 16 / (ε * m) *
      (K * ∑ x ∈ w, Q J x + B) := by
    intro J hJ
    have hJ' := mem_Icc.mp (hJs hJ)
    have := pivot_star (fun y => bit (F y) b J) E g (c := b - s) hw hbt hd (by omega)
      (fun x f => by unfold bit; split_ifs <;> norm_num)
      (fun x f => by unfold bit; split_ifs <;> norm_num) hg
      (fun x f g' hfg => bit_dep (F x) (by omega) f g' hfg) (hE J hJ) (hsum J hJ) hm hε
    rw [show b - (b - s) = s by omega] at this
    exact this
  -- average over J
  have havg : P ≤ 8 * ((t - b : ℕ) / (t : ℝ)) + ε * m + 16 / (ε * m) *
      (K * ∑ x ∈ w, (∑ J ∈ Js, Q J x) / #Js + B) := by
    have hsumJ := sum_le_sum hper
    rw [sum_const, nsmul_eq_mul] at hsumJ
    have heq : ∑ J ∈ Js, (8 * ((t - b : ℕ) / (t : ℝ)) + ε * m + 16 / (ε * m) *
        (K * ∑ x ∈ w, Q J x + B)) = #Js * (8 * ((t - b : ℕ) / (t : ℝ)) + ε * m + 16 / (ε * m) *
        (K * ∑ x ∈ w, (∑ J ∈ Js, Q J x) / #Js + B)) := by
      rw [← sum_div]
      simp only [mul_add, sum_add_distrib, sum_const, nsmul_eq_mul]
      rw [← mul_sum, ← mul_sum, sum_comm]
      field_simp
    rw [heq] at hsumJ
    exact le_of_mul_le_mul_left hsumJ hJpos
  refine havg.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by positivity)) le_rfl) hc))
  -- the J-average of Q is bounded by the cut term
  intro x _
  unfold cutTerm
  rw [hQ]
  simp only
  rw [div_le_iff₀ hJpos]
  calc ∑ J ∈ Js, (∑ D ∈ powersetCard (t - b) w,
          fx (fun y => bit (F y) b J) b t w x D * (1 - fx (fun y => bit (F y) b J) b t w x D)) /
          ((t.choose (t - b) : ℕ) : ℝ)
      = (∑ D ∈ powersetCard (t - b) w, ∑ J ∈ Js,
          fx (fun y => bit (F y) b J) b t w x D * (1 - fx (fun y => bit (F y) b J) b t w x D)) /
          ((t.choose (t - b) : ℕ) : ℝ) := by rw [← sum_div, sum_comm]
    _ ≤ (∑ D ∈ powersetCard (t - b) w, (if x ∈ D ∧ ∃ u ∈ F x, u ⊆ w \ D then
          ((R + #Js : ℝ) / #Js) * (1 - pJ (clean (F x) (w \ D)) b 0 (w \ D)) +
            pJ (F x \ clean (F x) (w \ D)) b 0 (w \ D) else 0) * #Js) /
          ((t.choose (t - b) : ℕ) : ℝ) := by
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        apply sum_le_sum
        intro D hD
        by_cases hxD' : x ∈ D ∧ ∃ u ∈ F x, u ⊆ w \ D
        · rw [if_pos hxD']
          have hxD := hxD'.1
          have hD' := mem_powersetCard.mp hD
          have hv : #(w \ D) = b := by rw [card_sdiff_of_subset hD'.1, hw, hD'.2]; omega
          have hrw : ∀ J ∈ Js, fx (fun y => bit (F y) b J) b t w x D *
              (1 - fx (fun y => bit (F y) b J) b t w x D) =
              pJ (F x) b J (w \ D) * (1 - pJ (F x) b J (w \ D)) := by
            intro J _; rw [fx_bit F hw hbt hD hxD]
          rw [sum_congr rfl hrw]
          have hcp := cut_pivot (F x) hv hRb Js (fun J hJ => by
            have := mem_Icc.mp (hJs hJ); exact mem_Icc.mpr ⟨by omega, this.2⟩)
          calc ∑ J ∈ Js, pJ (F x) b J (w \ D) * (1 - pJ (F x) b J (w \ D))
              ≤ (R + #Js) * (1 - pJ (clean (F x) (w \ D)) b 0 (w \ D)) +
                  #Js * pJ (F x \ clean (F x) (w \ D)) b 0 (w \ D) := hcp
            _ = _ := by field_simp
        · rw [if_neg hxD', zero_mul]
          apply le_of_eq
          apply sum_eq_zero
          intro J _
          by_cases hxD : x ∈ D
          · have hnone : ∀ u ∈ F x, ¬ u ⊆ w \ D := fun u hu hsub => hxD' ⟨hxD, u, hu, hsub⟩
            rw [fx_bit F hw hbt hD hxD, pJ_zero (F x) b J hnone, zero_mul]
          · unfold fx; rw [if_neg hxD, zero_mul]
    _ = _ := by rw [← sum_mul]; ring

end PivotCut

