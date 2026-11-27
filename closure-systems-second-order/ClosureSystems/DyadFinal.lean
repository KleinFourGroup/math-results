import ClosureSystems.PsiSplit

/-!
# One dyad, finished (C9 items 1–5, with the event of C10 kept)

`DyadBound.dyad_regroup` leaves `Σ_{|v| = b} Ψ(v) L(v)` with `L(v) = Σ_{t ∈ [t₁,t₂]} #{X_b = v, X_t live}`.
This file bounds it by quantities that no longer mention `v`. Per site `v` (`psi_L`):

* if some live site inside `v` is unlabelled, far protection leaves no live site of the dyad above `v`,
  so `L(v) = 0` (`L_zero_of_none`);
* `W(v) = ∅`: `Ψ(v) = 0`;
* `|W(v)| ≥ 2`: `Ψ(v) ≤ (K(ρ+1)+1)|W(v)|`, `L(v) ≤ #{X_b = v, W(v) ⊆ X_{t₂}}/(1-r)`, and
  `|W| P(W ⊆ X_{t₂} | X_b = v) ≤ 2x²` with `x = (t₂ - b)/(m - b)` (`desc_multi`, `req_multi`);
* `W(v) = {x}`: `Ψ(v) ≤ K(ρ(h + e + ξ) + ξ)`, and `ξ ≤ ξ_mid + ξ_bad` (`xi_split`: a deleted member of
  `F_x` has an exception inside `v`, at distance one or at least two). The parts `h`, `e`, `ξ_mid` are
  decoupled: `L(v) ≤ P(x ∈ X_{t₂} | X_b = v)/(1-r) = x/(1-r)`. The part `ξ_bad` keeps `X_t` live (Markov
  at `b`), which is what C10 needs to charge each bad edge once across all dyads.

Summed over `v` (`dyad_final`): the `h` part is at most `2 p₀` (`PivotGlue.pivot_no_hit_pool`), the `e` part
is `PoolChain.label_in_pivot`, the mid part `PivotGlue.mid_xi`, and the bad part becomes
`Σ_t #{some live site at a height ≤ b has a bad upper neighbour inside X_b, X_t live}`.
-/

open Finset
open scoped Nat

namespace DyadFinal

open ChainModel PoolChain PivotCut PivotPool DyadBound PsiSplit PivotGlue

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Summing the fibres of `X_b`. -/
lemma sum_fiber {b : ℕ} (hb : b ≤ Fintype.card α) (P : (α ≃ Fin (Fintype.card α)) → Prop)
    [DecidablePred P] :
    ∑ v ∈ powersetCard b (univ : Finset α),
      (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v ∧ P τ)) : ℝ) =
      #(univ.filter P) := by
  have hmaps : ∀ τ ∈ univ.filter P, pre τ b ∈ powersetCard b (univ : Finset α) := by
    intro τ _; rw [mem_powersetCard]; exact ⟨subset_univ _, card_pre τ hb⟩
  rw [card_eq_sum_card_fiberwise hmaps]
  push_cast
  apply sum_congr rfl; intro v _
  rw [filter_filter]
  congr 2
  apply filter_congr; intro τ _
  exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h2, h1⟩ => ⟨h1, h2⟩⟩

/-- Unlabelled live sites inside `v` leave no live site of the dyad above `v`. -/
lemma L_zero_of_none (C : Finset (Finset α)) (lab : Finset α → Option α) {b t₁ t₂ : ℕ}
    {v : Finset α} (hv : #v = b) (hbt : b < t₁) (ht₂ : t₂ ≤ Fintype.card α)
    (hP1 : ∀ q ∈ C, t₁ ≤ #q → #q ≤ t₂ → ∀ u ∈ C, #u ≤ b → u ⊆ q →
      ∃ y, lab u = some y ∧ y ∈ q ∧ y ∉ u)
    {u : Finset α} (hu : u ∈ C) (huv : u ⊆ v) (hnone : lab u = none) (t : ℕ) (ht : t ∈ Icc t₁ t₂) :
    #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v ∧ pre τ t ∈ C)) = 0 := by
  obtain ⟨ht1, ht2⟩ := mem_Icc.mp ht
  rw [card_eq_zero, filter_eq_empty_iff]
  rintro τ _ ⟨hb, htC⟩
  have hct : #(pre τ t) = t := card_pre τ (by omega)
  have hvt : v ⊆ pre τ t := by rw [← hb]; exact PoolChain.pre_mono τ (by omega)
  obtain ⟨y, hy, _, _⟩ := hP1 (pre τ t) htC (by omega) (by omega) u hu
    (by rw [← hv]; exact card_le_card huv) (huv.trans hvt)
  rw [hnone] at hy
  simp at hy

/-- The required count: `#{X_b = v, W ⊆ X_t} (m-b)_{|W|} ≤ #{X_b = v} (t-b)_{|W|}` for `W` disjoint from
`v`. -/
lemma req_count {b t : ℕ} {v Wr : Finset α} (hv : #v = b) (hWv : Disjoint v Wr) (hbt : b ≤ t)
    (htm : t ≤ Fintype.card α) :
    #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v ∧ Wr ⊆ pre τ t)) *
        (Fintype.card α - b).descFactorial #Wr ≤
      #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v)) *
        (t - b).descFactorial #Wr := by
  have hS : #(v ∪ Wr) = b + #Wr := by rw [card_union_of_disjoint hWv, hv]
  have heq : univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v ∧ Wr ⊆ pre τ t) =
      univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v ∧ v ∪ Wr ⊆ pre τ t) := by
    apply filter_congr; intro τ _
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, union_subset ?_ h2⟩
      rw [← h1]; exact PoolChain.pre_mono τ hbt
    · rintro ⟨h1, h2⟩; exact ⟨h1, subset_union_right.trans h2⟩
  rw [heq]
  by_cases hk : b + #Wr ≤ t
  · have := superset_prob subset_union_left hv hS hk htm
    rw [Nat.add_sub_cancel_left] at this
    exact this.le
  · have h0 : univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v ∧ v ∪ Wr ⊆ pre τ t) =
        ∅ := by
      rw [filter_eq_empty_iff]
      rintro τ _ ⟨_, h2⟩
      have := card_le_card h2
      rw [hS, card_pre τ htm] at this
      omega
    rw [h0]; simp

/-- `k (A)_k B² ≤ 2 A² (B)_k` for `k ≥ 2` and `2A ≤ B`: the multi-label sum `Σ_k k x^k` is `O(x²)`. -/
lemma desc_multi (A B : ℕ) (hAB : 2 * A ≤ B) : ∀ k, 2 ≤ k →
    k * A.descFactorial k * B ^ 2 ≤ 2 * A ^ 2 * B.descFactorial k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    have hA2 : A.descFactorial 2 = (A - 1) * A := by
      rw [Nat.descFactorial_succ, Nat.descFactorial_one]
    have hB2 : B.descFactorial 2 = (B - 1) * B := by
      rw [Nat.descFactorial_succ, Nat.descFactorial_one]
    rw [hA2, hB2]
    rcases Nat.eq_zero_or_pos A with h | h
    · subst h; simp
    · have h1 : (A - 1) * B ≤ A * (B - 1) := by
        have hB1 : 1 ≤ B := by omega
        zify [h, hB1]
        nlinarith
      calc 2 * ((A - 1) * A) * B ^ 2 = 2 * A * B * ((A - 1) * B) := by ring
        _ ≤ 2 * A * B * (A * (B - 1)) := Nat.mul_le_mul_left _ h1
        _ = 2 * A ^ 2 * ((B - 1) * B) := by ring
  | succ k hk ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
    have h1 : (k + 1) * (A - k) ≤ k * (B - k) := by
      rcases le_or_gt A k with h | h
      · rw [Nat.sub_eq_zero_of_le h]; simp
      · have hkB : k ≤ B := by omega
        zify [h.le, hkB]
        nlinarith
    have h2 := Nat.mul_le_mul h1 ih
    apply Nat.le_of_mul_le_mul_left _ (show 0 < k by omega)
    calc k * ((k + 1) * ((A - k) * A.descFactorial k) * B ^ 2)
        = (k + 1) * (A - k) * (k * A.descFactorial k * B ^ 2) := by ring
      _ ≤ k * (B - k) * (2 * A ^ 2 * B.descFactorial k) := h2
      _ = k * (2 * A ^ 2 * ((B - k) * B.descFactorial k)) := by ring

/-- **Several labels.** `|W| #{X_b = v, W ⊆ X_t} ≤ 2 ((t-b)/(m-b))² #{X_b = v}` when `|W| ≥ 2`. -/
lemma req_multi {b t : ℕ} {v Wr : Finset α} (hv : #v = b) (hWv : Disjoint v Wr) (hbt : b ≤ t)
    (htm : t ≤ Fintype.card α) (hx : 2 * (t - b) ≤ Fintype.card α - b) (hk : 2 ≤ #Wr) :
    (#Wr : ℝ) * #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v ∧ Wr ⊆ pre τ t)) ≤
      2 * (((t - b : ℕ) : ℝ) / ((Fintype.card α - b : ℕ) : ℝ)) ^ 2 *
        #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v)) := by
  have hrc := req_count hv hWv hbt htm
  set A := t - b with hA
  set B := Fintype.card α - b with hB
  set k := #Wr with hk'
  set Q := #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v ∧ Wr ⊆ pre τ t)) with hQ
  set P := #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v)) with hP
  have hkB : k ≤ B := by
    have h1 := card_union_of_disjoint hWv
    have h2 := card_le_univ (v ∪ Wr)
    omega
  have hD : 0 < B.descFactorial k := Nat.descFactorial_pos.mpr hkB
  have hdm := desc_multi A B hx k hk
  have hnat : k * Q * B ^ 2 ≤ 2 * A ^ 2 * P := by
    apply Nat.le_of_mul_le_mul_right _ hD
    calc k * Q * B ^ 2 * B.descFactorial k = (Q * B.descFactorial k) * (k * B ^ 2) := by ring
      _ ≤ (P * A.descFactorial k) * (k * B ^ 2) := Nat.mul_le_mul_right _ hrc
      _ = P * (k * A.descFactorial k * B ^ 2) := by ring
      _ ≤ P * (2 * A ^ 2 * B.descFactorial k) := Nat.mul_le_mul_left _ hdm
      _ = 2 * A ^ 2 * P * B.descFactorial k := by ring
  have hR : ((k * Q * B ^ 2 : ℕ) : ℝ) ≤ ((2 * A ^ 2 * P : ℕ) : ℝ) := by exact_mod_cast hnat
  push_cast at hR
  have hBpos : (0 : ℝ) < (B : ℝ) := by
    have : 0 < B := by omega
    exact_mod_cast this
  have heq : 2 * ((A : ℝ) / (B : ℝ)) ^ 2 * (P : ℝ) = (2 * (A : ℝ) ^ 2 * P) / (B : ℝ) ^ 2 := by
    field_simp
  rw [heq, le_div_iff₀ (by positivity)]
  linarith

/-- **The deleted members of `F_x` (C8, C9 item 5).** A visit to a deleted member `u` of `F_x` is a visit to
a live site with an exception `q ⊆ v`: at distance one (a bad upper neighbour) or at least two. -/
lemma xi_split (C : Finset (Finset α)) (lab : Finset α → Option α) {b : ℕ} {v : Finset α} {x : α}
    (hlab : ∀ u ∈ C, ∀ y, lab u = some y → y ∉ u) :
    pJ (F C lab x \ clean (F C lab x) v) b 0 v *
        #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v)) ≤
      #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v ∧
          ∃ i ∈ Finset.Icc (0:ℕ) b, pre τ i ∈ C ∧ ∃ q ∈ midExc C lab (pre τ i), q ⊆ pre τ b)) +
      #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v ∧
          ∃ i ∈ Finset.Icc (0:ℕ) b, pre τ i ∈ C ∧ ∃ q ∈ badUp C lab (pre τ i), q ⊆ pre τ b)) := by
  by_cases hP0 : #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v)) = 0
  · rw [hP0]; simp only [CharP.cast_eq_zero, mul_zero]; positivity
  unfold pJ
  rw [div_mul_cancel₀ _ (by exact_mod_cast hP0)]
  have hsub : univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
      pre τ b = v ∧ ∃ k ∈ Icc 0 b, pre τ (b - k) ∈ F C lab x \ clean (F C lab x) v) ⊆
      univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v ∧
          ∃ i ∈ Finset.Icc (0:ℕ) b, pre τ i ∈ C ∧ ∃ q ∈ midExc C lab (pre τ i), q ⊆ pre τ b) ∪
      univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v ∧
          ∃ i ∈ Finset.Icc (0:ℕ) b, pre τ i ∈ C ∧ ∃ q ∈ badUp C lab (pre τ i), q ⊆ pre τ b) := by
    intro τ hτ
    simp only [mem_filter, mem_univ, true_and] at hτ
    obtain ⟨hv, k, hk, hmem⟩ := hτ
    have hib : b - k ∈ Finset.Icc (0:ℕ) b := mem_Icc.mpr ⟨Nat.zero_le _, Nat.sub_le b k⟩
    rw [mem_sdiff] at hmem
    obtain ⟨huF, hnc⟩ := hmem
    have huv : pre τ (b - k) ⊆ v := by rw [← hv]; exact PoolChain.pre_mono τ (Nat.sub_le b k)
    have hq : ∃ q ∈ F C lab x, pre τ (b - k) ⊂ q ∧ q ⊆ v := by
      by_contra hno
      push_neg at hno
      apply hnc
      unfold clean
      rw [mem_filter, mem_filter]
      exact ⟨⟨huF, huv⟩, fun q hq huq => hno q hq huq⟩
    obtain ⟨q, hqF, huq, hqv⟩ := hq
    unfold F at huF hqF
    rw [mem_filter] at huF hqF
    have hqexc : q ∈ exc C lab (pre τ (b - k)) := by
      unfold exc; rw [mem_filter]
      refine ⟨hqF.1, huq, ?_⟩
      intro y hy
      rw [huF.2, Option.some.injEq] at hy
      rw [← hy]; exact hlab q hqF.1 x hqF.2
    have hlt : #(pre τ (b - k)) < #q := card_lt_card huq
    have hqb : q ⊆ pre τ b := by rw [hv]; exact hqv
    rw [mem_union]
    rcases (show #q = #(pre τ (b - k)) + 1 ∨ #(pre τ (b - k)) + 2 ≤ #q by omega) with h1 | h2
    · right
      simp only [mem_filter, mem_univ, true_and]
      refine ⟨hv, b - k, hib, huF.1, q, ?_, hqb⟩
      unfold badUp; rw [mem_filter]; exact ⟨hqexc, h1⟩
    · left
      simp only [mem_filter, mem_univ, true_and]
      refine ⟨hv, b - k, hib, huF.1, q, ?_, hqb⟩
      unfold midExc; rw [mem_filter]; exact ⟨hqexc, h2⟩
  have := (card_le_card hsub).trans (card_union_le _ _)
  exact_mod_cast this

/-- **`e` without unlabelled sites.** If every live site inside `v` is labelled, `e(v)` is the chance that
some live site at a height `≤ b` has its label inside `X_b`. -/
lemma e_nf (C : Finset (Finset α)) (lab : Finset α → Option α) {b : ℕ} {v : Finset α}
    (hnf : ∀ u ∈ C, u ⊆ v → lab u ≠ none) :
    eP C lab b v * #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v)) ≤
      #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v ∧
          ∃ i ∈ Finset.Icc (0:ℕ) b, pre τ i ∈ C ∧ ∃ y, lab (pre τ i) = some y ∧ y ∈ pre τ b)) := by
  by_cases hP0 : #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v)) = 0
  · rw [hP0]; simp
  unfold eP
  rw [div_mul_cancel₀ _ (by exact_mod_cast hP0)]
  apply Nat.cast_le.mpr
  apply card_le_card
  intro τ hτ
  simp only [mem_filter, mem_univ, true_and] at hτ ⊢
  obtain ⟨hv, i, hi, hiC, hcase⟩ := hτ
  refine ⟨hv, i, hi, hiC, ?_⟩
  have hiv : pre τ i ⊆ v := by rw [← hv]; exact PoolChain.pre_mono τ (mem_Icc.mp hi).2
  rcases hcase with hn | ⟨y, hy, hyv⟩
  · exact absurd hn (hnf _ hiC hiv)
  · exact ⟨y, hy, by rw [hv]; exact hyv⟩

/-- `h(v) #{X_b = v}` is the count of pasts with no live site. -/
lemma h_count (C : Finset (Finset α)) {b : ℕ} {v : Finset α} :
    hP C b v * #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v)) ≤
      #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
        pre τ b = v ∧ ∀ i ∈ Finset.Icc (0:ℕ) b, pre τ i ∉ C)) := by
  by_cases hP0 : #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v)) = 0
  · rw [hP0]; simp
  unfold hP
  rw [div_mul_cancel₀ _ (by exact_mod_cast hP0)]

lemma hP_nonneg (C : Finset (Finset α)) (b : ℕ) (v : Finset α) : 0 ≤ hP C b v := by
  unfold hP; positivity

lemma eP_nonneg (C : Finset (Finset α)) (lab : Finset α → Option α) (b : ℕ) (v : Finset α) :
    0 ≤ eP C lab b v := by
  unfold eP; positivity

/-- The algebra of the singleton case. -/
lemma combine_single {Ψv Lv P Hc Ec Mc Bc Bt Req h e ξ K ρ x r : ℝ}
    (hps : Ψv ≤ K * (ρ * (h + e + ξ) + ξ)) (hh : h * P ≤ Hc) (he : e * P ≤ Ec) (hξ : ξ * P ≤ Mc + Bc)
    (hrq : Req ≤ x * P) (hLreq : Lv * (1 - r) ≤ Req) (hBL : Bc * Lv = P * Bt)
    (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (hLv : 0 ≤ Lv) (hHc : 0 ≤ Hc) (hEc : 0 ≤ Ec) (hMc : 0 ≤ Mc)
    (hP : 0 < P) (hr : r < 1) :
    Ψv * Lv ≤ K * (x / (1 - r)) * (ρ * Hc + ρ * Ec + (ρ + 1) * Mc) + K * (ρ + 1) * Bt := by
  have h1r : 0 < 1 - r := by linarith
  have hρ1 : 0 ≤ ρ + 1 := by linarith
  have hA : 0 ≤ K * (ρ * Hc + ρ * Ec + (ρ + 1) * Mc) :=
    mul_nonneg hK (add_nonneg (add_nonneg (mul_nonneg hρ hHc) (mul_nonneg hρ hEc)) (mul_nonneg hρ1 hMc))
  have s1 : Ψv * Lv * P ≤ K * (ρ * (h * P + e * P + ξ * P) + ξ * P) * Lv := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hps hLv) hP.le
    calc Ψv * Lv * P ≤ K * (ρ * (h + e + ξ) + ξ) * Lv * P := this
      _ = K * (ρ * (h * P + e * P + ξ * P) + ξ * P) * Lv := by ring
  have s2 : K * (ρ * (h * P + e * P + ξ * P) + ξ * P) ≤
      K * (ρ * Hc + ρ * Ec + (ρ + 1) * Mc) + K * (ρ + 1) * Bc := by
    have k2 : K * (ρ * (h * P + e * P + ξ * P) + ξ * P) ≤
        K * (ρ * (Hc + Ec + (Mc + Bc)) + (Mc + Bc)) := by
      apply mul_le_mul_of_nonneg_left _ hK
      have := mul_le_mul_of_nonneg_left (show h * P + e * P + ξ * P ≤ Hc + Ec + (Mc + Bc) by linarith) hρ
      linarith
    linarith [k2]
  have s3 : K * (ρ * Hc + ρ * Ec + (ρ + 1) * Mc) * Lv ≤
      K * (ρ * Hc + ρ * Ec + (ρ + 1) * Mc) * (x * P / (1 - r)) := by
    apply mul_le_mul_of_nonneg_left _ hA
    rw [le_div_iff₀ h1r]; linarith
  have s4 : Ψv * Lv * P ≤
      (K * (x / (1 - r)) * (ρ * Hc + ρ * Ec + (ρ + 1) * Mc) + K * (ρ + 1) * Bt) * P := by
    have := mul_le_mul_of_nonneg_right s2 hLv
    calc Ψv * Lv * P ≤ K * (ρ * (h * P + e * P + ξ * P) + ξ * P) * Lv := s1
      _ ≤ (K * (ρ * Hc + ρ * Ec + (ρ + 1) * Mc) + K * (ρ + 1) * Bc) * Lv := this
      _ = K * (ρ * Hc + ρ * Ec + (ρ + 1) * Mc) * Lv + K * (ρ + 1) * (Bc * Lv) := by ring
      _ ≤ K * (ρ * Hc + ρ * Ec + (ρ + 1) * Mc) * (x * P / (1 - r)) + K * (ρ + 1) * (P * Bt) := by
          rw [hBL]; linarith [s3]
      _ = (K * (x / (1 - r)) * (ρ * Hc + ρ * Ec + (ρ + 1) * Mc) + K * (ρ + 1) * Bt) * P := by
          field_simp
  exact le_of_mul_le_mul_right s4 hP

/-- The algebra of the multi-label case. -/
lemma combine_multi {Ψv Lv P Req w K ρ x r : ℝ}
    (hpm : Ψv ≤ (K * (ρ + 1) + 1) * w) (hrm : w * Req ≤ 2 * x ^ 2 * P)
    (hLreq : Lv * (1 - r) ≤ Req) (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (hLv : 0 ≤ Lv) (hw : 0 ≤ w) (hr : r < 1) :
    Ψv * Lv ≤ (K * (ρ + 1) + 1) * (2 * x ^ 2 / (1 - r)) * P := by
  have h1r : 0 < 1 - r := by linarith
  have hc0 : 0 ≤ K * (ρ + 1) + 1 := add_nonneg (mul_nonneg hK (by linarith)) zero_le_one
  have m1 : Ψv * Lv ≤ (K * (ρ + 1) + 1) * w * Lv := mul_le_mul_of_nonneg_right hpm hLv
  have m2 : (K * (ρ + 1) + 1) * w * Lv * (1 - r) ≤ (K * (ρ + 1) + 1) * (2 * x ^ 2 * P) := by
    calc (K * (ρ + 1) + 1) * w * Lv * (1 - r) = (K * (ρ + 1) + 1) * (w * (Lv * (1 - r))) := by ring
      _ ≤ (K * (ρ + 1) + 1) * (w * Req) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLreq hw) hc0
      _ ≤ (K * (ρ + 1) + 1) * (2 * x ^ 2 * P) := mul_le_mul_of_nonneg_left hrm hc0
  rw [← le_div_iff₀ h1r] at m2
  calc Ψv * Lv ≤ (K * (ρ + 1) + 1) * w * Lv := m1
    _ ≤ (K * (ρ + 1) + 1) * (2 * x ^ 2 * P) / (1 - r) := m2
    _ = (K * (ρ + 1) + 1) * (2 * x ^ 2 / (1 - r)) * P := by ring

/-- The visits of the dyad require `W(v)` (far protection), as in `DyadBound.dyad_bound`. -/
lemma L_le_req (C : Finset (Finset α)) (lab : Finset α → Option α) {b t₁ t₂ : ℕ} {v : Finset α}
    (hv : #v = b) (hbt : b < t₁) (ht₂ : t₂ ≤ Fintype.card α)
    (hP1 : ∀ q ∈ C, t₁ ≤ #q → #q ≤ t₂ → ∀ u ∈ C, #u ≤ b → u ⊆ q →
      ∃ y, lab u = some y ∧ y ∈ q ∧ y ∉ u)
    {r : ℝ} (hr : r < 1)
    (hret : ∀ u ∈ C, t₁ ≤ #u → #u ≤ t₂ →
      (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
          pre τ #u = u ∧ ∃ i ∈ Ioc #u t₂, pre τ i ∈ C)) : ℝ) ≤
        r * #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ #u = u))) :
    ∑ t ∈ Icc t₁ t₂, (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
        pre τ b = v ∧ pre τ t ∈ C)) : ℝ) ≤
      (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
        pre τ b = v ∧ W C lab v ⊆ pre τ t₂)) : ℝ) / (1 - r) := by
  apply PoolChain.visits_given_required C (b := b) (lo := t₁) (H := t₂) hbt.le ht₂ hr _ hret
  intro q hq hvq h1 h2 x hx
  unfold W at hx
  rw [mem_filter] at hx
  obtain ⟨_, u, hu, huv, hlx⟩ := hx.2
  obtain ⟨y, hy, hyq, _⟩ := hP1 q hq h1 h2 u hu (by rw [← hv]; exact card_le_card huv)
    (huv.trans hvq)
  rw [hlx, Option.some.injEq] at hy
  exact hy ▸ hyq

/-- Markov at `b` for the bad-edge part: past event times future count. -/
lemma bad_markov (C : Finset (Finset α)) (lab : Finset α → Option α) {b t : ℕ} {v : Finset α}
    (hbt : b ≤ t) :
    (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v ∧
        (∃ i ∈ Finset.Icc (0:ℕ) b, pre τ i ∈ C ∧ ∃ q ∈ badUp C lab (pre τ i), q ⊆ pre τ b) ∧
        pre τ t ∈ C)) : ℝ) *
      #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v)) =
    #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v ∧
        ∃ i ∈ Finset.Icc (0:ℕ) b, pre τ i ∈ C ∧ ∃ q ∈ badUp C lab (pre τ i), q ⊆ pre τ b)) *
      #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v ∧ pre τ t ∈ C)) := by
  have hmk := markov (a := b) (v := v)
    (fun f => ∃ i ∈ Finset.Icc (0:ℕ) b, f i ∈ C ∧ ∃ q ∈ badUp C lab (f i), q ⊆ f b)
    (fun f => f t ∈ C)
    (fun f g hfg => by
      have hb' : f b = g b := hfg b le_rfl
      constructor
      · rintro ⟨i, hi, h1, q, hq, h2⟩
        have hi' : f i = g i := hfg i (mem_Icc.mp hi).2
        exact ⟨i, hi, by rw [← hi']; exact h1, q, by rw [← hi']; exact hq, by rw [← hb']; exact h2⟩
      · rintro ⟨i, hi, h1, q, hq, h2⟩
        have hi' : f i = g i := hfg i (mem_Icc.mp hi).2
        exact ⟨i, hi, by rw [hi']; exact h1, q, by rw [hi']; exact hq, by rw [hb']; exact h2⟩)
    (fun f g hfg => by rw [hfg t hbt])
  exact_mod_cast hmk

/-- **Per site `v`.** The three parts of `Ψ(v) L(v)`: decoupled (`h`, `e`, mid), multi-label, and bad
edges with `X_t` live. -/
theorem psi_L (C : Finset (Finset α)) (lab : Finset α → Option α) {b R t₁ t₂ : ℕ} (Js : Finset ℕ)
    {K r : ℝ} (hK : 0 ≤ K) (hr : r < 1) {v : Finset α} (hv : #v = b)
    (hbt : b < t₁) (ht12 : t₁ ≤ t₂) (ht₂ : t₂ ≤ Fintype.card α)
    (hx : 2 * (t₂ - b) ≤ Fintype.card α - b)
    (hlab : ∀ u ∈ C, ∀ y, lab u = some y → y ∉ u)
    (hP1 : ∀ q ∈ C, t₁ ≤ #q → #q ≤ t₂ → ∀ u ∈ C, #u ≤ b → u ⊆ q →
      ∃ y, lab u = some y ∧ y ∈ q ∧ y ∉ u)
    (hret : ∀ u ∈ C, t₁ ≤ #u → #u ≤ t₂ →
      (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
          pre τ #u = u ∧ ∃ i ∈ Ioc #u t₂, pre τ i ∈ C)) : ℝ) ≤
        r * #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ #u = u))) :
    Ψ C lab b R Js K v * ∑ t ∈ Icc t₁ t₂,
        (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v ∧ pre τ t ∈ C)) : ℝ) ≤
      K * ((((t₂ - b : ℕ) : ℝ) / ((Fintype.card α - b : ℕ) : ℝ)) / (1 - r)) *
          (((R + #Js : ℝ) / #Js) * (if #(W C lab v) = 1 then
              (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
                pre τ b = v ∧ ∀ i ∈ Finset.Icc (0:ℕ) b, pre τ i ∉ C)) : ℝ) else 0) +
            ((R + #Js : ℝ) / #Js) * #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v ∧
              ∃ i ∈ Finset.Icc (0:ℕ) b, pre τ i ∈ C ∧ ∃ y, lab (pre τ i) = some y ∧ y ∈ pre τ b)) +
            ((R + #Js : ℝ) / #Js + 1) * #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
              pre τ b = v ∧
              ∃ i ∈ Finset.Icc (0:ℕ) b, pre τ i ∈ C ∧ ∃ q ∈ midExc C lab (pre τ i), q ⊆ pre τ b))) +
        (K * ((R + #Js : ℝ) / #Js + 1) + 1) *
          (2 * (((t₂ - b : ℕ) : ℝ) / ((Fintype.card α - b : ℕ) : ℝ)) ^ 2 / (1 - r)) *
          #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v)) +
        K * ((R + #Js : ℝ) / #Js + 1) * ∑ t ∈ Icc t₁ t₂,
          (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v ∧
            (∃ i ∈ Finset.Icc (0:ℕ) b, pre τ i ∈ C ∧ ∃ q ∈ badUp C lab (pre τ i), q ⊆ pre τ b) ∧
            pre τ t ∈ C)) : ℝ) := by
  have hreq := L_le_req C lab hv hbt ht₂ hP1 hr hret
  have hbad : ∀ t ∈ Icc t₁ t₂, _ := fun t ht =>
    bad_markov C lab (b := b) (t := t) (v := v) (by have := (mem_Icc.mp ht).1; omega)
  have hpsi0 := Ψ_nonneg C lab b R Js hK v
  set ρ : ℝ := (R + #Js : ℝ) / #Js with hρ
  set x : ℝ := ((t₂ - b : ℕ) : ℝ) / ((Fintype.card α - b : ℕ) : ℝ) with hxdef
  set P : ℝ := (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v)) : ℝ) with hPdef
  set Hc : ℝ := (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
    pre τ b = v ∧ ∀ i ∈ Finset.Icc (0:ℕ) b, pre τ i ∉ C)) : ℝ) with hHc
  set Ec : ℝ := (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v ∧
    ∃ i ∈ Finset.Icc (0:ℕ) b, pre τ i ∈ C ∧ ∃ y, lab (pre τ i) = some y ∧ y ∈ pre τ b)) : ℝ) with hEc
  set Mc : ℝ := (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v ∧
    ∃ i ∈ Finset.Icc (0:ℕ) b, pre τ i ∈ C ∧ ∃ q ∈ midExc C lab (pre τ i), q ⊆ pre τ b)) : ℝ) with hMc
  set Bc : ℝ := (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v ∧
    ∃ i ∈ Finset.Icc (0:ℕ) b, pre τ i ∈ C ∧ ∃ q ∈ badUp C lab (pre τ i), q ⊆ pre τ b)) : ℝ) with hBc
  set Req : ℝ := (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
    pre τ b = v ∧ W C lab v ⊆ pre τ t₂)) : ℝ) with hReq
  set Lv : ℝ := ∑ t ∈ Icc t₁ t₂,
    (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v ∧ pre τ t ∈ C)) : ℝ) with hLv
  set Bt : ℝ := ∑ t ∈ Icc t₁ t₂, (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v ∧
    (∃ i ∈ Finset.Icc (0:ℕ) b, pre τ i ∈ C ∧ ∃ q ∈ badUp C lab (pre τ i), q ⊆ pre τ b) ∧
    pre τ t ∈ C)) : ℝ) with hBt
  have hρ0 : 0 ≤ ρ := by positivity
  have hx0 : 0 ≤ x := by positivity
  have h1r : 0 < 1 - r := by linarith
  have hPpos : 0 < P := by rw [hPdef, level_count hv]; push_cast; positivity
  have hHc0 : 0 ≤ Hc := Nat.cast_nonneg _
  have hEc0 : 0 ≤ Ec := Nat.cast_nonneg _
  have hMc0 : 0 ≤ Mc := Nat.cast_nonneg _
  have hBc0 : 0 ≤ Bc := Nat.cast_nonneg _
  have hReq0 : 0 ≤ Req := Nat.cast_nonneg _
  have hLv0 : 0 ≤ Lv := sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hBt0 : 0 ≤ Bt := sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hIf0 : 0 ≤ (if #(W C lab v) = 1 then Hc else 0) := by
    split_ifs
    · exact hHc0
    · exact le_refl 0
  have hxr : 0 ≤ x / (1 - r) := div_nonneg hx0 h1r.le
  have hρ1 : 0 ≤ ρ + 1 := by linarith
  have hKρ : 0 ≤ K * (ρ + 1) + 1 := add_nonneg (mul_nonneg hK hρ1) zero_le_one
  have hx2r : 0 ≤ 2 * x ^ 2 / (1 - r) := div_nonneg (mul_nonneg zero_le_two (sq_nonneg x)) h1r.le
  have hT1 : 0 ≤ K * (x / (1 - r)) *
      (ρ * (if #(W C lab v) = 1 then Hc else 0) + ρ * Ec + (ρ + 1) * Mc) :=
    mul_nonneg (mul_nonneg hK hxr)
      (add_nonneg (add_nonneg (mul_nonneg hρ0 hIf0) (mul_nonneg hρ0 hEc0)) (mul_nonneg hρ1 hMc0))
  have hT2 : 0 ≤ (K * (ρ + 1) + 1) * (2 * x ^ 2 / (1 - r)) * P :=
    mul_nonneg (mul_nonneg hKρ hx2r) hPpos.le
  have hT3 : 0 ≤ K * (ρ + 1) * Bt := mul_nonneg (mul_nonneg hK hρ1) hBt0
  by_cases hnone : ∃ u ∈ C, u ⊆ v ∧ lab u = none
  · obtain ⟨u, hu, huv, hn⟩ := hnone
    have hL0 : Lv = 0 := by
      rw [hLv]; apply sum_eq_zero; intro t ht
      rw [L_zero_of_none C lab hv hbt ht₂ hP1 hu huv hn t ht]; simp
    rw [hL0, mul_zero]; linarith
  push_neg at hnone
  have hWv : Disjoint v (W C lab v) := by
    rw [disjoint_left]; intro y hyv hyW
    unfold W at hyW; rw [mem_filter] at hyW; exact hyW.2.1 hyv
  have hLreq : Lv * (1 - r) ≤ Req := by rw [← le_div_iff₀ h1r]; exact hreq
  rcases (show #(W C lab v) = 0 ∨ #(W C lab v) = 1 ∨ 2 ≤ #(W C lab v) by omega) with h0 | h1 | h2
  · rw [psi_empty C lab b R Js K (card_eq_zero.mp h0), zero_mul]; linarith
  · obtain ⟨x0, hx0W⟩ := card_eq_one.mp h1
    simp only [h1, ↓reduceIte]
    have hps := psi_singleton C lab (R := R) Js hK hv hx0W
    rw [← hρ] at hps
    have hh := h_count C (b := b) (v := v)
    have he := e_nf C lab (b := b) hnone
    have hξ := xi_split C lab (b := b) (v := v) (x := x0) hlab
    rw [← hPdef] at hh he hξ
    rw [← hHc] at hh
    rw [← hEc] at he
    rw [← hMc, ← hBc] at hξ
    -- the singleton required count
    have hrq : Req ≤ x * P := by
      have hc := req_count hv hWv (by omega : b ≤ t₂) ht₂
      rw [h1, Nat.descFactorial_one, Nat.descFactorial_one] at hc
      have hcR : Req * ((Fintype.card α - b : ℕ) : ℝ) ≤ P * ((t₂ - b : ℕ) : ℝ) := by
        rw [hReq, hPdef]; exact_mod_cast hc
      have hmb : (0:ℝ) < ((Fintype.card α - b : ℕ) : ℝ) := by
        have : 0 < Fintype.card α - b := by omega
        exact_mod_cast this
      rw [hxdef, div_mul_eq_mul_div, le_div_iff₀ hmb]
      linarith
    -- the bad part, by Markov
    have hBL : Bc * Lv = P * Bt := by
      rw [hLv, hBt, mul_sum, mul_sum]
      apply sum_congr rfl; intro t ht
      have := hbad t ht
      linarith
    have := combine_single hps hh he hξ hrq hLreq hBL hK hρ0 hLv0 hHc0 hEc0 hMc0 hPpos hr
    linarith
  · have hpm := psi_multi C lab b R Js hK v
    rw [← hρ] at hpm
    have hrm := req_multi hv hWv (by omega : b ≤ t₂) ht₂ hx h2
    rw [← hReq, ← hPdef, ← hxdef] at hrm
    have := combine_multi hpm hrm hLreq hK hρ0 hLv0 (Nat.cast_nonneg _) hr
    linarith

/-- **One dyad, finished.** With `K = (t₂ - b - 1 + s)/s`, `ρ = (R + |Js|)/|Js|`, `x = (t₂ - b)/(m - b)`
and `c = 16/(εμ)`:

    Σ_{t ∈ [t₁,t₂]} #{X_t live, some live height in [lo, a₀]}
      ≤ 2 Σ_t (8(t-b)/t + εμ) #{X_t live}
        + 2c [ K x/(1-r) (2ρ #{no live height ≤ H} + ρ Lab + (ρ+1) Mid)
               + (K(ρ+1)+1) (2x²/(1-r)) m! + K(ρ+1) Σ_t #{bad edge below X_b, X_t live} ],

where `Lab = Σ_{a ≤ b} Σ_{u ∈ C_a} #{X_a = u} (b-a)/(m-a)` (`label_in_pivot`) and
`Mid = Σ_{a ≤ b} Σ_{u ∈ C_a} |midExc u| (b-a)₂/(m-a)₂ #{X_a = u}` (`mid_xi`). -/
theorem dyad_final (C : Finset (Finset α)) (lab : Finset α → Option α) {lo a₀ b s R t₁ t₂ H Ex : ℕ}
    (hbt : b < t₁) (ht12 : t₁ ≤ t₂) (ht₂H : t₂ ≤ H) (hH : H ≤ Fintype.card α)
    (hd : 3 ≤ t₁ - b) (hs : 1 ≤ s) (hRa : R + a₀ ≤ b) (h2b : 2 * b ≤ t₁ + lo)
    (hsmall : 2 * ((H - b) + Ex) ≤ Fintype.card α - b)
    (Js : Finset ℕ) (hJs : Js ⊆ Icc s R) (hJne : Js.Nonempty)
    (hlab : ∀ u ∈ C, ∀ y, lab u = some y → y ∉ u)
    (hExc : ∀ u ∈ C, #(exc C lab u) ≤ Ex)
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
        2 * (16 / (ε * μ)) * (
          ((t₂ - b - 1 + s : ℕ) / (s : ℝ)) *
            ((((t₂ - b : ℕ) : ℝ) / ((Fintype.card α - b : ℕ) : ℝ)) / (1 - r)) *
            (((R + #Js : ℝ) / #Js) * (2 * (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
                ∀ i ∈ Finset.Icc (0:ℕ) H, pre τ i ∉ C)) : ℝ)) +
             ((R + #Js : ℝ) / #Js) * ∑ a ∈ Finset.Icc (0:ℕ) b, ∑ u ∈ C.filter (fun u => #u = a),
                (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a = u)) : ℝ) *
                  (((b - a : ℕ) : ℝ) / ((Fintype.card α - a : ℕ) : ℝ)) +
             ((R + #Js : ℝ) / #Js + 1) * ∑ a ∈ Finset.Icc (0:ℕ) b, ∑ u ∈ C.filter (fun u => #u = a),
                (#(midExc C lab u) : ℝ) *
                  ((((b - a).descFactorial 2 : ℕ) : ℝ) /
                    (((Fintype.card α - a).descFactorial 2 : ℕ) : ℝ)) *
                  #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a = u))) +
          (((t₂ - b - 1 + s : ℕ) / (s : ℝ)) * ((R + #Js : ℝ) / #Js + 1) + 1) *
            (2 * (((t₂ - b : ℕ) : ℝ) / ((Fintype.card α - b : ℕ) : ℝ)) ^ 2 / (1 - r)) *
            ((Fintype.card α)! : ℝ) +
          ((t₂ - b - 1 + s : ℕ) / (s : ℝ)) * ((R + #Js : ℝ) / #Js + 1) * ∑ t ∈ Icc t₁ t₂,
            (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
              (∃ i ∈ Finset.Icc (0:ℕ) b, pre τ i ∈ C ∧ ∃ q ∈ badUp C lab (pre τ i), q ⊆ pre τ b) ∧
              pre τ t ∈ C)) : ℝ)) := by
  have hbm : b ≤ Fintype.card α := by omega
  have ht₂ : t₂ ≤ Fintype.card α := ht₂H.trans hH
  have hx : 2 * (t₂ - b) ≤ Fintype.card α - b := by omega
  have hbH : b < H := by omega
  have hm3 : b + 3 ≤ Fintype.card α := by omega
  have hK0 : (0:ℝ) ≤ ((t₂ - b - 1 + s : ℕ) / (s : ℝ)) := by positivity
  have hρ0 : (0:ℝ) ≤ (R + #Js : ℝ) / #Js := by positivity
  have hx0 : (0:ℝ) ≤ ((t₂ - b : ℕ) : ℝ) / ((Fintype.card α - b : ℕ) : ℝ) := by positivity
  have h1r : 0 < 1 - r := by linarith
  have hreg := dyad_regroup C lab hbt ht12 ht₂ hd hs hRa h2b Js hJs hJne hP1 hμ hε
  refine hreg.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  -- the sums over v
  have hSE := sum_fiber hbm (fun τ : α ≃ Fin (Fintype.card α) =>
    ∃ i ∈ Finset.Icc (0:ℕ) b, pre τ i ∈ C ∧ ∃ y, lab (pre τ i) = some y ∧ y ∈ pre τ b)
  have hSM := sum_fiber hbm (fun τ : α ≃ Fin (Fintype.card α) =>
    ∃ i ∈ Finset.Icc (0:ℕ) b, pre τ i ∈ C ∧ ∃ q ∈ midExc C lab (pre τ i), q ⊆ pre τ b)
  have hSB : ∑ v ∈ powersetCard b (univ : Finset α), ∑ t ∈ Icc t₁ t₂,
      (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v ∧
        (∃ i ∈ Finset.Icc (0:ℕ) b, pre τ i ∈ C ∧ ∃ q ∈ badUp C lab (pre τ i), q ⊆ pre τ b) ∧
        pre τ t ∈ C)) : ℝ) =
      ∑ t ∈ Icc t₁ t₂, (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
        (∃ i ∈ Finset.Icc (0:ℕ) b, pre τ i ∈ C ∧ ∃ q ∈ badUp C lab (pre τ i), q ⊆ pre τ b) ∧
        pre τ t ∈ C)) : ℝ) := by
    rw [sum_comm]
    apply sum_congr rfl; intro t _
    exact sum_fiber hbm (fun τ : α ≃ Fin (Fintype.card α) =>
      (∃ i ∈ Finset.Icc (0:ℕ) b, pre τ i ∈ C ∧ ∃ q ∈ badUp C lab (pre τ i), q ⊆ pre τ b) ∧
        pre τ t ∈ C)
  have hSP : ∑ v ∈ powersetCard b (univ : Finset α),
      (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v)) : ℝ) =
      ((Fintype.card α)! : ℝ) := by
    have hmaps : ∀ τ ∈ (univ : Finset (α ≃ Fin (Fintype.card α))),
        pre τ b ∈ powersetCard b (univ : Finset α) := by
      intro τ _; rw [mem_powersetCard]; exact ⟨subset_univ _, card_pre τ hbm⟩
    have := card_eq_sum_card_fiberwise hmaps
    rw [card_univ, card_orderings] at this
    exact_mod_cast this.symm
  have hLab := label_in_pivot C lab (lo := 0) (b := b) hlab (by omega)
  have hMid := mid_xi C lab (lo := 0) (b := b) (by omega)
  -- the pivots: no live height
  have hSH : ∑ v ∈ powersetCard b (univ : Finset α), (if #(W C lab v) = 1 then
      (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
        pre τ b = v ∧ ∀ i ∈ Finset.Icc (0:ℕ) b, pre τ i ∉ C)) : ℝ) else 0) ≤
      2 * (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
        ∀ i ∈ Finset.Icc (0:ℕ) H, pre τ i ∉ C)) : ℝ) := by
    rw [← sum_filter]
    set Piv := (powersetCard b (univ : Finset α)).filter (fun v => #(W C lab v) = 1) with hPiv
    have hsrcex : ∀ v ∈ Piv, ∃ p : Finset α × α,
        p.1 ∈ C ∧ p.1 ⊆ v ∧ lab p.1 = some p.2 ∧ p.2 ∉ v := by
      intro v hv
      rw [hPiv, mem_filter] at hv
      obtain ⟨y, hy⟩ := card_eq_one.mp hv.2
      have hyW : y ∈ W C lab v := by rw [hy]; exact mem_singleton_self y
      unfold W at hyW; rw [mem_filter] at hyW
      obtain ⟨_, hyv, u, hu, huv, hl⟩ := hyW
      exact ⟨(u, y), hu, huv, hl, hyv⟩
    rcases Piv.eq_empty_or_nonempty with hE | ⟨v₀, hv₀⟩
    · rw [hE, sum_empty]; positivity
    · obtain ⟨p₀, -⟩ := hsrcex v₀ hv₀
      obtain ⟨pick, hpick⟩ : ∃ pick : Finset α → Finset α × α, ∀ v ∈ Piv,
          (pick v).1 ∈ C ∧ (pick v).1 ⊆ v ∧ lab (pick v).1 = some (pick v).2 ∧ (pick v).2 ∉ v := by
        classical
        refine ⟨fun v => if h : ∃ p : Finset α × α,
          p.1 ∈ C ∧ p.1 ⊆ v ∧ lab p.1 = some p.2 ∧ p.2 ∉ v then Classical.choose h else p₀, ?_⟩
        intro v hv
        have h := hsrcex v hv
        simp only [dif_pos h]
        exact Classical.choose_spec h
      have hnh := pivot_no_hit_pool C lab (lo := 0) (b := b) (H := H) (Ex := Ex) Piv
        (fun v => (pick v).1) (fun v => (pick v).2) (Nat.zero_le b) hbH hH hm3
        (fun v hv => (mem_powersetCard.mp (mem_filter.mp hv).1).2) (fun v hv => (hpick v hv).2.1)
        (fun v hv => ⟨(hpick v hv).2.2.1, (hpick v hv).2.2.2⟩) (fun v hv => hExc _ (hpick v hv).1)
        hsmall
      exact_mod_cast hnh
  -- per site, then sum
  have hper : ∀ v ∈ powersetCard b (univ : Finset α), _ := fun v hv =>
    psi_L C lab (R := R) Js hK0 hr (mem_powersetCard.mp hv).2 hbt ht12 ht₂ hx hlab hP1 hret
  refine (sum_le_sum hper).trans ?_
  set K : ℝ := ((t₂ - b - 1 + s : ℕ) / (s : ℝ)) with hK
  set ρ : ℝ := (R + #Js : ℝ) / #Js with hρ
  set x : ℝ := ((t₂ - b : ℕ) : ℝ) / ((Fintype.card α - b : ℕ) : ℝ) with hxdef
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, sum_add_distrib,
    sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, hSB, hSP, hSE, hSM]
  have hxr : 0 ≤ x / (1 - r) := div_nonneg hx0 h1r.le
  have hA : 0 ≤ K * (x / (1 - r)) := mul_nonneg hK0 hxr
  have hρ1 : 0 ≤ ρ + 1 := by linarith
  have e1 : ρ * ∑ v ∈ powersetCard b (univ : Finset α), (if #(W C lab v) = 1 then
      (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
        pre τ b = v ∧ ∀ i ∈ Finset.Icc (0:ℕ) b, pre τ i ∉ C)) : ℝ) else 0) ≤
      ρ * (2 * (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
        ∀ i ∈ Finset.Icc (0:ℕ) H, pre τ i ∉ C)) : ℝ)) := mul_le_mul_of_nonneg_left hSH hρ0
  have e2 := mul_le_mul_of_nonneg_left hLab hρ0
  have e3 := mul_le_mul_of_nonneg_left hMid hρ1
  have e4 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add e1 e2) e3) hA
  linarith

end DyadFinal

