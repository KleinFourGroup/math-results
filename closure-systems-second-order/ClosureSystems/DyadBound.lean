import ClosureSystems.DyadSum

/-!
# The dyad bound (C9, second part)

Sum `DyadSum.level_gap` over the levels `t ∈ [t₁, t₂]` of a dyad and decouple at `X_b`. By far protection
(P1) every live site at a level of the dyad that contains `v = X_b` contains `W(v)`; with return chance at
most `r < 1` at the live sites of the dyad, `PoolChain.visits_given_required` gives
`Σ_t P(X_t live | X_b = v) ≤ P(W(v) ⊆ X_{t₂} | X_b = v)/(1 - r)`. So (`dyad_bound`)

    Σ_{t ∈ [t₁,t₂]} #{X_t live, some live height in [lo, a₀]}
      ≤ 2 Σ_t (8(t-b)/t + εμ) #{X_t live}
        + (32/(εμ)) Σ_{|v| = b} Ψ(v) #{X_b = v, W(v) ⊆ X_{t₂}} / (1 - r),

    Ψ(v) = K Σ_{x ∈ W(v)} (((R + |Js|)/|Js|) η'_x(v) + ξ_x(v)) + g(v),   K = (t₂ - b - 1 + s)/s.

Every term on the right is a past quantity at `v` times the chance of acquiring `W(v)` by the top of the
dyad: the form in which C9 items 1–5 and C10 finish the estimate.
-/

open Finset
open scoped Nat

namespace DyadBound

open ChainModel PivotInstance PivotCut PivotPool DyadSum

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The per-label charge `((R + |Js|)/|Js|) η'_x(v) + ξ_x(v)`. -/
noncomputable def term (C : Finset (Finset α)) (lab : Finset α → Option α) (b R : ℕ) (Js : Finset ℕ)
    (x : α) (v : Finset α) : ℝ :=
  ((R + #Js : ℝ) / #Js) * (1 - pJ (clean (F C lab x) v) b 0 v) +
    pJ (F C lab x \ clean (F C lab x) v) b 0 v

lemma term_nonneg (C : Finset (Finset α)) (lab : Finset α → Option α) (b R : ℕ) (Js : Finset ℕ)
    (x : α) (v : Finset α) : 0 ≤ term C lab b R Js x v := by
  unfold term
  have h1 := pJ_le_one (clean (F C lab x) v) b 0 v
  have h2 := pJ_nonneg (F C lab x \ clean (F C lab x) v) b 0 v
  have h3 : (0 : ℝ) ≤ (R + #Js : ℝ) / #Js := by positivity
  nlinarith

/-- `Ψ(v) = K Σ_{x ∈ W(v)} term_x(v) + g(v)`. -/
noncomputable def Ψ (C : Finset (Finset α)) (lab : Finset α → Option α) (b R : ℕ) (Js : Finset ℕ)
    (K : ℝ) (v : Finset α) : ℝ :=
  K * ∑ x ∈ W C lab v, term C lab b R Js x v + g C lab v

lemma Ψ_nonneg (C : Finset (Finset α)) (lab : Finset α → Option α) (b R : ℕ) (Js : Finset ℕ)
    {K : ℝ} (hK : 0 ≤ K) (v : Finset α) : 0 ≤ Ψ C lab b R Js K v := by
  unfold Ψ
  have := sum_nonneg (fun x (_ : x ∈ W C lab v) => term_nonneg C lab b R Js x v)
  have := g_nonneg C lab v
  positivity

/-- **The dyad bound, regrouped at `X_b`.** Before the decoupling, the Ψ part is
`Σ_{|v| = b} Ψ(v) Σ_{t ∈ [t₁,t₂]} #{X_b = v, X_t live}`. Each level `t` needs `t - lo ≤ 2 (t - b)` for the
bridge step (C4); this holds at every `t ≥ t₁` when `2b ≤ t₁ + lo`. -/
theorem dyad_regroup (C : Finset (Finset α)) (lab : Finset α → Option α) {lo a₀ b s R t₁ t₂ : ℕ}
    (hbt : b < t₁) (ht12 : t₁ ≤ t₂) (ht₂ : t₂ ≤ Fintype.card α) (hd : 3 ≤ t₁ - b) (hs : 1 ≤ s) (hRa : R + a₀ ≤ b)
    (h2b : 2 * b ≤ t₁ + lo) (Js : Finset ℕ) (hJs : Js ⊆ Icc s R) (hJne : Js.Nonempty)
    (hP1 : ∀ q ∈ C, t₁ ≤ #q → #q ≤ t₂ → ∀ u ∈ C, #u ≤ b → u ⊆ q →
      ∃ y, lab u = some y ∧ y ∈ q ∧ y ∉ u)
    {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε) :
    ∑ t ∈ Icc t₁ t₂, (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
        pre τ t ∈ C ∧ ∃ a ∈ Icc lo a₀, pre τ a ∈ C)) : ℝ) ≤
      2 * ∑ t ∈ Icc t₁ t₂, (8 * ((t - b : ℕ) / (t : ℝ)) + ε * μ) *
          #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t ∈ C)) +
        2 * (16 / (ε * μ)) * ∑ v ∈ powersetCard b (univ : Finset α),
          Ψ C lab b R Js ((t₂ - b - 1 + s : ℕ) / (s : ℝ)) v *
            ∑ t ∈ Icc t₁ t₂, (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
              pre τ b = v ∧ pre τ t ∈ C)) : ℝ) := by
  set K : ℝ := ((t₂ - b - 1 + s : ℕ) / (s : ℝ)) with hK
  set c : ℝ := 16 / (ε * μ) with hc
  have hc0 : 0 ≤ c := by positivity
  have hK0 : 0 ≤ K := by positivity
  have hbm : b ≤ Fintype.card α := by omega
  -- level by level
  have hlev : ∀ t ∈ Icc t₁ t₂, (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
      pre τ t ∈ C ∧ ∃ a ∈ Icc lo a₀, pre τ a ∈ C)) : ℝ) ≤
      2 * ((8 * ((t - b : ℕ) / (t : ℝ)) + ε * μ) *
          #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t ∈ C))) +
        2 * c * ∑ τ ∈ univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t ∈ C),
          Ψ C lab b R Js K (pre τ b) := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := mem_Icc.mp ht
    have hlg := level_gap C lab (lo := lo) (a₀ := a₀) (b := b) (s := s) (t := t) (R := R)
      (by omega) (by omega) (by omega) hs hRa (by omega) Js hJs hJne
      (fun w hw hwt u hu h1 h2 h3 => hP1 w hw (by omega) (by omega) u hu
        (by omega) h3) hμ hε
    rw [← hc] at hlg
    refine hlg.trans ?_
    have hKt : ((t - b - 1 + s : ℕ) / (s : ℝ)) ≤ K := by
      rw [hK]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast (show t - b - 1 + s ≤ t₂ - b - 1 + s by omega)
    have hinner : ∑ τ ∈ univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t ∈ C),
        (((t - b - 1 + s : ℕ) / (s : ℝ)) * ∑ x ∈ W C lab (pre τ b),
            (((R + #Js : ℝ) / #Js) * (1 - pJ (clean (F C lab x) (pre τ b)) b 0 (pre τ b)) +
              pJ (F C lab x \ clean (F C lab x) (pre τ b)) b 0 (pre τ b)) +
          g C lab (pre τ b)) ≤
        ∑ τ ∈ univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t ∈ C),
          Ψ C lab b R Js K (pre τ b) := by
      apply sum_le_sum
      intro τ _
      unfold Ψ term
      have hs0 := sum_nonneg (fun x (_ : x ∈ W C lab (pre τ b)) => term_nonneg C lab b R Js x (pre τ b))
      have : ((t - b - 1 + s : ℕ) / (s : ℝ)) * ∑ x ∈ W C lab (pre τ b), term C lab b R Js x (pre τ b) ≤
          K * ∑ x ∈ W C lab (pre τ b), term C lab b R Js x (pre τ b) :=
        mul_le_mul_of_nonneg_right hKt hs0
      unfold term at this
      linarith
    have := mul_le_mul_of_nonneg_left hinner hc0
    linarith
  -- sum over the levels, and regroup by X_b
  have hregroup : ∑ t ∈ Icc t₁ t₂, ∑ τ ∈ univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t ∈ C),
      Ψ C lab b R Js K (pre τ b) =
      ∑ v ∈ powersetCard b (univ : Finset α), Ψ C lab b R Js K v *
        ∑ t ∈ Icc t₁ t₂, (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
          pre τ b = v ∧ pre τ t ∈ C)) : ℝ) := by
    have hmaps : ∀ t, ∀ τ ∈ univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t ∈ C),
        pre τ b ∈ powersetCard b (univ : Finset α) := by
      intro t τ _
      rw [mem_powersetCard]; exact ⟨subset_univ _, card_pre τ hbm⟩
    rw [sum_congr rfl (fun t _ => (sum_fiberwise_of_maps_to (hmaps t)
      (fun τ => Ψ C lab b R Js K (pre τ b))).symm), sum_comm]
    apply sum_congr rfl; intro v _
    rw [mul_sum]
    apply sum_congr rfl; intro t _
    have hf : (univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t ∈ C)).filter
        (fun τ => pre τ b = v) =
        univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v ∧ pre τ t ∈ C) := by
      rw [filter_filter]; apply filter_congr; intro τ _
      exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h2, h1⟩ => ⟨h1, h2⟩⟩
    rw [sum_congr rfl (fun τ hτ => by rw [(mem_filter.mp hτ).2]), sum_const, nsmul_eq_mul, mul_comm,
      hf]
  calc ∑ t ∈ Icc t₁ t₂, (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
        pre τ t ∈ C ∧ ∃ a ∈ Icc lo a₀, pre τ a ∈ C)) : ℝ)
      ≤ ∑ t ∈ Icc t₁ t₂, (2 * ((8 * ((t - b : ℕ) / (t : ℝ)) + ε * μ) *
          #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t ∈ C))) +
        2 * c * ∑ τ ∈ univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t ∈ C),
          Ψ C lab b R Js K (pre τ b)) := sum_le_sum hlev
    _ = 2 * ∑ t ∈ Icc t₁ t₂, (8 * ((t - b : ℕ) / (t : ℝ)) + ε * μ) *
          #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t ∈ C)) +
        2 * c * ∑ v ∈ powersetCard b (univ : Finset α), Ψ C lab b R Js K v *
          ∑ t ∈ Icc t₁ t₂, (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
            pre τ b = v ∧ pre τ t ∈ C)) : ℝ) := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, hregroup]

/-- **The dyad bound.** The regrouped form, with `Σ_t #{X_b = v, X_t live}` replaced by
`#{X_b = v, W(v) ⊆ X_{t₂}}/(1 - r)` (`PoolChain.visits_given_required`, far protection making `W(v)` a
required set). -/
theorem dyad_bound (C : Finset (Finset α)) (lab : Finset α → Option α) {lo a₀ b s R t₁ t₂ : ℕ}
    (hbt : b < t₁) (ht12 : t₁ ≤ t₂) (ht₂ : t₂ ≤ Fintype.card α) (hd : 3 ≤ t₁ - b) (hs : 1 ≤ s) (hRa : R + a₀ ≤ b)
    (h2b : 2 * b ≤ t₁ + lo) (Js : Finset ℕ) (hJs : Js ⊆ Icc s R) (hJne : Js.Nonempty)
    (hP1 : ∀ q ∈ C, t₁ ≤ #q → #q ≤ t₂ → ∀ u ∈ C, #u ≤ b → u ⊆ q →
      ∃ y, lab u = some y ∧ y ∈ q ∧ y ∉ u)
    {r : ℝ} (hr : r < 1)
    (hret : ∀ u ∈ C, t₁ ≤ #u → #u ≤ t₂ →
      (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
          pre τ #u = u ∧ ∃ i ∈ Ioc #u t₂, pre τ i ∈ C)) : ℝ) ≤
        r * #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ #u = u)))
    {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε) :
    ∑ t ∈ Icc t₁ t₂, (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
        pre τ t ∈ C ∧ ∃ a ∈ Icc lo a₀, pre τ a ∈ C)) : ℝ) ≤
      2 * ∑ t ∈ Icc t₁ t₂, (8 * ((t - b : ℕ) / (t : ℝ)) + ε * μ) *
          #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t ∈ C)) +
        2 * (16 / (ε * μ)) * ∑ v ∈ powersetCard b (univ : Finset α),
          Ψ C lab b R Js ((t₂ - b - 1 + s : ℕ) / (s : ℝ)) v *
            ((#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
              pre τ b = v ∧ W C lab v ⊆ pre τ t₂)) : ℝ) / (1 - r)) := by
  set K : ℝ := ((t₂ - b - 1 + s : ℕ) / (s : ℝ)) with hK
  have hK0 : 0 ≤ K := by positivity
  -- visits at the levels of the dyad require W(v)
  have hvis : ∀ v ∈ powersetCard b (univ : Finset α),
      ∑ t ∈ Icc t₁ t₂, (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
          pre τ b = v ∧ pre τ t ∈ C)) : ℝ) ≤
        (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
          pre τ b = v ∧ W C lab v ⊆ pre τ t₂)) : ℝ) / (1 - r) := by
    intro v hv
    have hvb := (mem_powersetCard.mp hv).2
    apply PoolChain.visits_given_required C (b := b) (lo := t₁) (H := t₂) (by omega) ht₂ hr _ hret
    intro q hq hvq h1 h2 x hx
    unfold W at hx
    rw [mem_filter] at hx
    obtain ⟨_, u, hu, huv, hlx⟩ := hx.2
    obtain ⟨y, hy, hyq, _⟩ := hP1 q hq h1 h2 u hu (by rw [← hvb]; exact card_le_card huv)
      (huv.trans hvq)
    rw [hlx, Option.some.injEq] at hy
    exact hy ▸ hyq
  refine (dyad_regroup C lab hbt ht12 ht₂ hd hs hRa h2b Js hJs hJne hP1 hμ hε).trans ?_
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum
  intro v hv
  exact mul_le_mul_of_nonneg_left (hvis v hv) (Ψ_nonneg C lab b R Js hK0 v)

end DyadBound

