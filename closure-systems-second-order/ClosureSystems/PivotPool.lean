import ClosureSystems.PivotCut

/-!
# The one-site pivot bound for the pool (C5's hypotheses discharged)

Research/PivotCut.lean proves C5–C8 at one site `w` for bits `Y^J_x` under two hypotheses: the event
forces `Σ_{x ∈ w ∖ X_b} Y^J_x ≥ 1`, and `Σ_{x ∈ w ∖ X_b} Y^J_x ≤ 1 + g(X_b)`. Here they are derived from
the pool. Live sites `C` carry labels `lab u` outside `u`. Put

* `F x` = the live sites with label `x` (so `Y^J_x` = "the past of `X_b` visits a live site with label `x`
  at deletion size `≥ J`");
* `W v` = the labels outside `v` of live sites inside `v`;
* `g v = 1_{|W v| ≥ 2} |W v|`;
* the event `early`: some live site at a height `a ∈ [lo, a₀]` has its label outside `X_b`.

`pivot_pool`: if every live site at a height in `[lo, a₀]` inside `w` has its label in `w` (far
protection (P1), since `t - a₀ ≥ G`), and the cut levels satisfy `Js ⊆ [s, R]` with `R + a₀ ≤ b`, then

    P(early | X_t = w) ≤ 8d/t + εm + (16/(εm)) (((d-1+s)/s) Σ_x cutTerm_x + E_D g(w ∖ D)).

This is the probability in C4 bounded by C5–C8, with every bit and label named.

`gap_le_two_early` (C4): given `X_t = w`, the chance of any live height in `[lo, a₀]` is at most twice the
chance of `early`; condition on the first live height and its site `u`, whose label lies in `w ∖ u`, and use
`PoolChain.bridge_avoid_past`. `pivot_gap` combines the two: C4–C8 at one site for the pool.
-/

open Finset
open scoped Nat

namespace PivotPool

open ChainModel PivotInstance PivotCut

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The live sites with label `x`. -/
def F (C : Finset (Finset α)) (lab : Finset α → Option α) (x : α) : Finset (Finset α) :=
  C.filter (fun u => lab u = some x)

/-- The labels outside `v` of live sites inside `v`. -/
def W (C : Finset (Finset α)) (lab : Finset α → Option α) (v : Finset α) : Finset α :=
  univ.filter (fun y => y ∉ v ∧ ∃ u ∈ C, u ⊆ v ∧ lab u = some y)

/-- `g(v) = 1_{|W(v)| ≥ 2} |W(v)|`. -/
def g (C : Finset (Finset α)) (lab : Finset α → Option α) (v : Finset α) : ℝ :=
  if 2 ≤ #(W C lab v) then (#(W C lab v) : ℝ) else 0

/-- Some live site at a height in `[lo, a₀]` has its label outside `X_b`. -/
def early (C : Finset (Finset α)) (lab : Finset α → Option α) (lo a₀ b : ℕ) (f : ℕ → Finset α) :
    Prop :=
  ∃ a ∈ Icc lo a₀, f a ∈ C ∧ ∃ y, lab (f a) = some y ∧ y ∉ f b

instance (C : Finset (Finset α)) (lab : Finset α → Option α) (lo a₀ b : ℕ) :
    DecidablePred (early C lab lo a₀ b) := by
  intro f; unfold early; infer_instance

lemma g_nonneg (C : Finset (Finset α)) (lab : Finset α → Option α) (v : Finset α) : 0 ≤ g C lab v := by
  unfold g; split_ifs <;> positivity

lemma card_W_le (C : Finset (Finset α)) (lab : Finset α → Option α) (v : Finset α) :
    (#(W C lab v) : ℝ) ≤ 1 + g C lab v := by
  unfold g
  split_ifs with h
  · linarith
  · push_neg at h
    have : #(W C lab v) ≤ 1 := by omega
    have : (#(W C lab v) : ℝ) ≤ 1 := by exact_mod_cast this
    linarith

/-- The bits are `0/1`, and a bit is `1` only for a label in `W(X_b)`. -/
lemma bits_le_W (C : Finset (Finset α)) (lab : Finset α → Option α) {b J : ℕ} {w : Finset α}
    (τ : α ≃ Fin (Fintype.card α)) :
    ∑ x ∈ w \ pre τ b, bit (F C lab x) b J (pre τ) ≤ (#(W C lab (pre τ b)) : ℝ) := by
  have hle : ∑ x ∈ w \ pre τ b, bit (F C lab x) b J (pre τ) ≤
      ∑ x ∈ w \ pre τ b, (if x ∈ W C lab (pre τ b) then (1 : ℝ) else 0) := by
    apply sum_le_sum
    intro x hx
    unfold bit
    split_ifs with h1 h2
    · exact le_refl _
    · exfalso; apply h2
      obtain ⟨k, _, hk⟩ := h1
      unfold W
      rw [mem_filter]
      refine ⟨mem_univ _, (mem_sdiff.mp hx).2, pre τ (b - k), ?_⟩
      unfold F at hk
      rw [mem_filter] at hk
      exact ⟨hk.1, PoolChain.pre_mono τ (Nat.sub_le b k), hk.2⟩
    · norm_num
    · exact le_refl _
  refine hle.trans ?_
  rw [sum_boole]
  exact_mod_cast card_le_card (fun x hx => (mem_filter.mp hx).2)

/-- **The one-site pivot bound for the pool.** -/
theorem pivot_pool (C : Finset (Finset α)) (lab : Finset α → Option α) {lo a₀ b s t R : ℕ}
    {w : Finset α} (hw : #w = t) (hbt : b ≤ t) (hd : 3 ≤ t - b) (hs : 1 ≤ s) (hRa : R + a₀ ≤ b)
    (Js : Finset ℕ) (hJs : Js ⊆ Icc s R) (hJne : Js.Nonempty)
    (hP1 : ∀ u ∈ C, lo ≤ #u → #u ≤ a₀ → u ⊆ w → ∀ y, lab u = some y → y ∈ w)
    {m ε : ℝ} (hm : 0 < m) (hε : 0 < ε) :
    (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
        pre τ t = w ∧ early C lab lo a₀ b (pre τ))) : ℝ) /
        #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t = w)) ≤
      8 * ((t - b : ℕ) / (t : ℝ)) + ε * m + 16 / (ε * m) *
        (((t - b - 1 + s : ℕ) / (s : ℝ)) * ∑ x ∈ w, cutTerm (F C lab x) b t R Js w x +
          HyperPairs.ex (t - b) (fun D : Finset w => g C lab (w \ emb w D))) := by
  have htm : t ≤ Fintype.card α := hw ▸ card_le_univ w
  apply pivot_cut (F C lab) (early C lab lo a₀ b) (g C lab) hw hbt hd hs (by omega) Js hJs hJne
    (g_nonneg C lab) _ _ hm hε
  · -- the event forces a bit
    intro J hJ τ hτ hE
    have hJ' := mem_Icc.mp (hJs hJ)
    obtain ⟨a, ha, haC, y, hy, hyb⟩ := hE
    have ha' := mem_Icc.mp ha
    have hab : a ≤ b := by omega
    have hcard : #(pre τ a) = a := card_pre τ (by omega)
    have hsub : pre τ a ⊆ w := hτ ▸ PoolChain.pre_mono τ (by omega)
    have hyw : y ∈ w := hP1 _ haC (by omega) (by omega) hsub y hy
    have hbit : bit (F C lab y) b J (pre τ) = 1 := by
      unfold bit
      rw [if_pos]
      refine ⟨b - a, mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      rw [show b - (b - a) = a by omega]
      unfold F; rw [mem_filter]; exact ⟨haC, hy⟩
    have hy' : y ∈ w \ pre τ b := mem_sdiff.mpr ⟨hyw, hyb⟩
    have hnn : ∀ x ∈ w \ pre τ b, 0 ≤ bit (F C lab x) b J (pre τ) := by
      intro x _; unfold bit; split_ifs <;> norm_num
    calc (1 : ℝ) = bit (F C lab y) b J (pre τ) := hbit.symm
      _ ≤ ∑ x ∈ w \ pre τ b, bit (F C lab x) b J (pre τ) := single_le_sum hnn hy'
  · -- the bits sum to at most 1 + g
    intro J _ τ _
    exact (bits_le_W C lab τ).trans (card_W_le C lab _)


/-! ## The bridge enlargement for the pool (C4) -/

/-- **C4 for the pool.** Given `X_t = w`, the chance of a live height in `[lo, a₀]` is at most twice the
chance of the event `early`. Condition on the first live height `a` and its site `u`; given these and
`X_t = w`, the label of `u` (which lies in `w ∖ u`) avoids `X_b` with chance `(t-b)/(t-a) ≥ 1/2`. -/
theorem gap_le_two_early (C : Finset (Finset α)) (lab : Finset α → Option α) {lo a₀ b t : ℕ}
    {w : Finset α} (hw : #w = t) (ha₀b : a₀ ≤ b) (hbt : b < t) (hhalf : t - lo ≤ 2 * (t - b))
    (hP1 : ∀ u ∈ C, lo ≤ #u → #u ≤ a₀ → u ⊆ w → ∃ y, lab u = some y ∧ y ∈ w ∧ y ∉ u) :
    #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
        pre τ t = w ∧ ∃ a ∈ Icc lo a₀, pre τ a ∈ C)) ≤
      2 * #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
        pre τ t = w ∧ early C lab lo a₀ b (pre τ))) := by
  classical
  have htm : t ≤ Fintype.card α := hw ▸ card_le_univ w
  set piece : ℕ → Finset (α ≃ Fin (Fintype.card α)) := fun a => univ.filter (fun τ =>
    pre τ t = w ∧ pre τ a ∈ C ∧ ∀ i ∈ Ico lo a, pre τ i ∉ C) with hpiece_def
  set sub : ℕ → Finset (α ≃ Fin (Fintype.card α)) := fun a => univ.filter (fun τ =>
    (pre τ t = w ∧ pre τ a ∈ C ∧ ∀ i ∈ Ico lo a, pre τ i ∉ C) ∧
      ∃ y, lab (pre τ a) = some y ∧ y ∉ pre τ b) with hsub_def
  -- the first live height covers the event
  have hcover : univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
      pre τ t = w ∧ ∃ a ∈ Icc lo a₀, pre τ a ∈ C) ⊆ (Icc lo a₀).biUnion piece := by
    intro τ hτ
    simp only [mem_filter, mem_univ, true_and] at hτ
    obtain ⟨hτw, hex⟩ := hτ
    have hex' : ∃ a, a ∈ Icc lo a₀ ∧ pre τ a ∈ C := by
      obtain ⟨a, ha, h⟩ := hex; exact ⟨a, ha, h⟩
    rw [mem_biUnion]
    refine ⟨Nat.find hex', (Nat.find_spec hex').1, ?_⟩
    simp only [hpiece_def, mem_filter, mem_univ, true_and]
    refine ⟨hτw, (Nat.find_spec hex').2, ?_⟩
    intro i hi hiC
    have hi' := mem_Ico.mp hi
    have hmin := Nat.find_min hex' hi'.2
    apply hmin
    have := (mem_Icc.mp (Nat.find_spec hex').1).2
    exact ⟨mem_Icc.mpr ⟨hi'.1, by omega⟩, hiC⟩
  -- each piece is at most twice its sub-piece (the bridge)
  have hpiece : ∀ a ∈ Icc lo a₀, #(piece a) ≤ 2 * #(sub a) := by
    intro a ha
    have ha' := mem_Icc.mp ha
    have hmaps : ∀ τ ∈ piece a, pre τ a ∈ C.filter (fun u => #u = a ∧ u ⊆ w) := by
      intro τ hτ
      simp only [hpiece_def, mem_filter, mem_univ, true_and] at hτ
      rw [mem_filter]
      exact ⟨hτ.2.1, card_pre τ (by omega), hτ.1 ▸ PoolChain.pre_mono τ (by omega)⟩
    have hmaps' : ∀ τ ∈ sub a, pre τ a ∈ C.filter (fun u => #u = a ∧ u ⊆ w) := by
      intro τ hτ
      apply hmaps
      simp only [hsub_def, mem_filter, mem_univ, true_and] at hτ
      simp only [hpiece_def, mem_filter, mem_univ, true_and]
      exact hτ.1
    rw [card_eq_sum_card_fiberwise hmaps, card_eq_sum_card_fiberwise hmaps', mul_sum]
    apply sum_le_sum
    intro u hu
    rw [mem_filter] at hu
    obtain ⟨huC, hua, huw⟩ := hu
    obtain ⟨y, hy, hyw, hyu⟩ := hP1 u huC (by omega) (by omega) huw
    have hbr := PoolChain.bridge_avoid_past (a := a) (b := b) (t := t) (u := u) (w := w) (x := y)
      (fun f => ∀ i ∈ Ico lo a, f i ∉ C)
      (fun f g hfg => by
        constructor
        · intro h i hi; rw [← hfg i (by have := (mem_Ico.mp hi).2; omega)]; exact h i hi
        · intro h i hi; rw [hfg i (by have := (mem_Ico.mp hi).2; omega)]; exact h i hi)
      huw hua hw (by omega) hbt.le hyw hyu
    have e1 : (piece a).filter (fun τ => pre τ a = u) = univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
        pre τ a = u ∧ (∀ i ∈ Ico lo a, pre τ i ∉ C) ∧ pre τ t = w) := by
      simp only [hpiece_def, filter_filter]
      apply filter_congr; intro τ _
      constructor
      · rintro ⟨⟨h1, _, h3⟩, h4⟩; exact ⟨h4, h3, h1⟩
      · rintro ⟨h4, h3, h1⟩; exact ⟨⟨h1, h4 ▸ huC, h3⟩, h4⟩
    have e2 : (sub a).filter (fun τ => pre τ a = u) = univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
        pre τ a = u ∧ (∀ i ∈ Ico lo a, pre τ i ∉ C) ∧ (pre τ t = w ∧ y ∉ pre τ b)) := by
      simp only [hsub_def, filter_filter]
      apply filter_congr; intro τ _
      constructor
      · rintro ⟨⟨⟨h1, _, h3⟩, y', hy', hy'b⟩, h4⟩
        rw [h4, hy, Option.some.injEq] at hy'
        exact ⟨h4, h3, h1, hy' ▸ hy'b⟩
      · rintro ⟨h4, h3, h1, hyb⟩
        exact ⟨⟨⟨h1, h4 ▸ huC, h3⟩, y, h4 ▸ hy, hyb⟩, h4⟩
    rw [e1, e2]
    -- piece_u (t - b) = sub_u (t - a) ≤ sub_u · 2 (t - b)
    apply Nat.le_of_mul_le_mul_right _ (show 0 < t - b by omega)
    calc #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
          pre τ a = u ∧ (∀ i ∈ Ico lo a, pre τ i ∉ C) ∧ pre τ t = w)) * (t - b)
        = #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
          pre τ a = u ∧ (∀ i ∈ Ico lo a, pre τ i ∉ C) ∧ (pre τ t = w ∧ y ∉ pre τ b))) * (t - a) :=
          hbr.symm
      _ ≤ #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
          pre τ a = u ∧ (∀ i ∈ Ico lo a, pre τ i ∉ C) ∧ (pre τ t = w ∧ y ∉ pre τ b))) *
            (2 * (t - b)) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  -- the sub-pieces are disjoint and lie in the event `early`
  have hdisj : ∀ a ∈ Icc lo a₀, ∀ a' ∈ Icc lo a₀, a ≠ a' → Disjoint (sub a) (sub a') := by
    intro a ha a' ha' hne
    rw [disjoint_left]
    intro τ h1 h2
    simp only [hsub_def, mem_filter, mem_univ, true_and] at h1 h2
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact h2.1.2.2 a (mem_Ico.mpr ⟨(mem_Icc.mp ha).1, h⟩) h1.1.2.1
    · exact h1.1.2.2 a' (mem_Ico.mpr ⟨(mem_Icc.mp ha').1, h⟩) h2.1.2.1
  have hsubE : (Icc lo a₀).biUnion sub ⊆ univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
      pre τ t = w ∧ early C lab lo a₀ b (pre τ)) := by
    intro τ hτ
    rw [mem_biUnion] at hτ
    obtain ⟨a, ha, hτa⟩ := hτ
    simp only [hsub_def, mem_filter, mem_univ, true_and] at hτa
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨hτa.1.1, a, ha, hτa.1.2.1, hτa.2⟩
  calc #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
        pre τ t = w ∧ ∃ a ∈ Icc lo a₀, pre τ a ∈ C))
      ≤ #((Icc lo a₀).biUnion piece) := card_le_card hcover
    _ ≤ ∑ a ∈ Icc lo a₀, #(piece a) := card_biUnion_le
    _ ≤ ∑ a ∈ Icc lo a₀, 2 * #(sub a) := sum_le_sum hpiece
    _ = 2 * #((Icc lo a₀).biUnion sub) := by rw [card_biUnion hdisj, mul_sum]
    _ ≤ _ := Nat.mul_le_mul_left _ (card_le_card hsubE)

/-- **C4–C8 at one site for the pool.** Given `X_t = w`, the chance of a live height in `[lo, a₀]` is at
most twice the bound of `pivot_pool`. -/
theorem pivot_gap (C : Finset (Finset α)) (lab : Finset α → Option α) {lo a₀ b s t R : ℕ}
    {w : Finset α} (hw : #w = t) (hbt : b < t) (hd : 3 ≤ t - b) (hs : 1 ≤ s) (hRa : R + a₀ ≤ b)
    (hhalf : t - lo ≤ 2 * (t - b)) (Js : Finset ℕ) (hJs : Js ⊆ Icc s R) (hJne : Js.Nonempty)
    (hP1 : ∀ u ∈ C, lo ≤ #u → #u ≤ a₀ → u ⊆ w → ∃ y, lab u = some y ∧ y ∈ w ∧ y ∉ u)
    {m ε : ℝ} (hm : 0 < m) (hε : 0 < ε) :
    (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
        pre τ t = w ∧ ∃ a ∈ Icc lo a₀, pre τ a ∈ C)) : ℝ) /
        #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t = w)) ≤
      2 * (8 * ((t - b : ℕ) / (t : ℝ)) + ε * m + 16 / (ε * m) *
        (((t - b - 1 + s : ℕ) / (s : ℝ)) * ∑ x ∈ w, cutTerm (F C lab x) b t R Js w x +
          HyperPairs.ex (t - b) (fun D : Finset w => g C lab (w \ emb w D)))) := by
  have hS : (0 : ℝ) < #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t = w)) := by
    rw [level_count hw]; push_cast; positivity
  have h2 := gap_le_two_early C lab hw (by omega) hbt hhalf hP1
  have h2R : (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
      pre τ t = w ∧ ∃ a ∈ Icc lo a₀, pre τ a ∈ C)) : ℝ) ≤
      2 * #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
        pre τ t = w ∧ early C lab lo a₀ b (pre τ))) := by exact_mod_cast h2
  have hpp := pivot_pool C lab hw hbt.le hd hs hRa Js hJs hJne
    (fun u hu h1 h2 h3 y hy => by
      obtain ⟨y', hy', hy'w, _⟩ := hP1 u hu h1 h2 h3
      rw [hy, Option.some.injEq] at hy'
      exact hy' ▸ hy'w) hm hε
  calc (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
        pre τ t = w ∧ ∃ a ∈ Icc lo a₀, pre τ a ∈ C)) : ℝ) /
        #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t = w))
      ≤ 2 * ((#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
          pre τ t = w ∧ early C lab lo a₀ b (pre τ))) : ℝ) /
          #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t = w))) := by
        rw [mul_div_assoc']
        exact div_le_div_of_nonneg_right h2R hS.le
    _ ≤ _ := mul_le_mul_of_nonneg_left hpp (by norm_num)

end PivotPool

