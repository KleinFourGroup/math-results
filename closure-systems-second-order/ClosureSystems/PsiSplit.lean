import ClosureSystems.DyadBound
import ClosureSystems.PivotGlue

/-!
# Splitting Ψ(v) by the number of labels (C9, third part)

The dyad bound (Research/DyadBound.lean) leaves `Σ_{|v| = b} Ψ(v) P(W(v) ⊆ X_{t₂} | X_b = v)`, with
`Ψ(v) = K Σ_{x ∈ W(v)} term_x(v) + g(v)` and `term_x(v) = ((R+|Js|)/|Js|) η'_x(v) + ξ_x(v)`.

* `psi_empty`: if `W(v) = ∅` then `Ψ(v) = 0`.
* `term_singleton` (C8 inclusion at a singleton pivot): if `W(v) ⊆ {x}`, then
  `η'_x(v) ≤ h(v) + e(v) + ξ_x(v)`, so `term_x(v) ≤ ((R+|Js|)/|Js|)(h + e + ξ_x)(v) + ξ_x(v)`. Here, given
  `X_b = v`, `h(v)` is the chance that no live site lies at a height `≤ b`, `e(v)` the chance that some
  live site at a height `≤ b` is unlabelled or has its label in `v`, and `ξ_x(v)` the chance of a visit to a
  deleted member of `F_x` (`PivotGlue.miss_inclusion`).
* `psi_singleton`: hence `Ψ(v) ≤ K (((R+|Js|)/|Js|)(h + e + ξ_x)(v) + ξ_x(v))` when `W(v) = {x}`.
* `psi_multi`: `Ψ(v) ≤ (K ((R+|Js|)/|Js| + 1) + 1) |W(v)|` always.
-/

open Finset
open scoped Nat

namespace PsiSplit

open ChainModel PivotInstance PivotCut PivotPool DyadBound

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `h(v)`: given `X_b = v`, no live site at a height `≤ b`. -/
noncomputable def hP (C : Finset (Finset α)) (b : ℕ) (v : Finset α) : ℝ :=
  (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
      pre τ b = v ∧ ∀ i ∈ Finset.Icc (0:ℕ) b, pre τ i ∉ C)) : ℝ) /
    #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v))

/-- `e(v)`: given `X_b = v`, some live site at a height `≤ b` is unlabelled or has its label in `v`. -/
noncomputable def eP (C : Finset (Finset α)) (lab : Finset α → Option α) (b : ℕ) (v : Finset α) : ℝ :=
  (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
      pre τ b = v ∧ ∃ i ∈ Finset.Icc (0:ℕ) b, pre τ i ∈ C ∧ (lab (pre τ i) = none ∨
        ∃ y, lab (pre τ i) = some y ∧ y ∈ v))) : ℝ) /
    #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v))

lemma psi_empty (C : Finset (Finset α)) (lab : Finset α → Option α) (b R : ℕ) (Js : Finset ℕ)
    (K : ℝ) {v : Finset α} (hW : W C lab v = ∅) : Ψ C lab b R Js K v = 0 := by
  unfold Ψ g
  rw [hW]
  simp

lemma reindex_past {b : ℕ} (τ : α ≃ Fin (Fintype.card α)) (G : Finset (Finset α)) :
    (∃ k ∈ Finset.Icc (0:ℕ) b, pre τ (b - k) ∈ G) ↔ (∃ i ∈ Finset.Icc (0:ℕ) b, pre τ i ∈ G) := by
  constructor
  · rintro ⟨k, hk, h⟩
    exact ⟨b - k, mem_Icc.mpr ⟨Nat.zero_le _, Nat.sub_le b k⟩, h⟩
  · rintro ⟨i, hi, h⟩
    have hib := (mem_Icc.mp hi).2
    exact ⟨b - i, mem_Icc.mpr ⟨Nat.zero_le _, Nat.sub_le b i⟩, by rw [show b - (b - i) = i by omega]; exact h⟩

/-- **`η' ≤ h + e + ξ` in probabilities.** -/
lemma eta_le (C : Finset (Finset α)) (lab : Finset α → Option α) {b : ℕ} {v : Finset α} {x : α}
    (hv : #v = b) (hsing : ∀ u ∈ C, u ⊆ v → ∀ y, lab u = some y → y ∈ v ∨ y = x) :
    1 - pJ (clean (F C lab x) v) b 0 v ≤
      hP C b v + eP C lab b v + pJ (F C lab x \ clean (F C lab x) v) b 0 v := by
  have hV : (0 : ℝ) < #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v)) := by
    rw [level_count hv]; push_cast; positivity
  set S := univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v) with hS
  -- the miss count
  have hsplit := card_filter_add_card_filter_not (s := S)
    (fun τ => ∃ k ∈ Finset.Icc (0:ℕ) b, pre τ (b - k) ∈ clean (F C lab x) v)
  have h1 : S.filter (fun τ => ∃ k ∈ Finset.Icc (0:ℕ) b, pre τ (b - k) ∈ clean (F C lab x) v) =
      univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
        pre τ b = v ∧ ∃ k ∈ Finset.Icc (0:ℕ) b, pre τ (b - k) ∈ clean (F C lab x) v) := by
    rw [hS, filter_filter]
  have h2 : S.filter (fun τ => ¬ ∃ k ∈ Finset.Icc (0:ℕ) b, pre τ (b - k) ∈ clean (F C lab x) v) =
      univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
        pre τ b = v ∧ ∀ i ∈ Finset.Icc (0:ℕ) b, pre τ i ∉ clean (F C lab x) v) := by
    rw [hS, filter_filter]; apply filter_congr; intro τ _
    rw [reindex_past τ]; push_neg; rfl
  rw [h1, h2] at hsplit
  have hmiss := PivotGlue.miss_inclusion C (clean (F C lab x) v) lab (lo := 0) (b := b) (v := v)
    (x := x) hsing
  have hξ : univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
      pre τ b = v ∧ ∃ i ∈ Finset.Icc (0:ℕ) b, pre τ i ∈ (C.filter (fun u => lab u = some x)) \
        clean (F C lab x) v) =
      univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
        pre τ b = v ∧ ∃ k ∈ Finset.Icc (0:ℕ) b, pre τ (b - k) ∈ F C lab x \ clean (F C lab x) v) := by
    apply filter_congr; intro τ _
    rw [reindex_past τ]; rfl
  rw [hξ] at hmiss
  unfold pJ hP eP
  rw [← add_div, ← add_div, le_div_iff₀ hV, sub_mul, one_mul, div_mul_cancel₀ _ hV.ne']
  have hsplitR : (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
      pre τ b = v ∧ ∃ k ∈ Finset.Icc (0:ℕ) b, pre τ (b - k) ∈ clean (F C lab x) v)) : ℝ) +
      #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
        pre τ b = v ∧ ∀ i ∈ Finset.Icc (0:ℕ) b, pre τ i ∉ clean (F C lab x) v)) = #S := by
    exact_mod_cast hsplit
  have hmissR : (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
      pre τ b = v ∧ ∀ i ∈ Finset.Icc (0:ℕ) b, pre τ i ∉ clean (F C lab x) v)) : ℝ) ≤
      #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
          pre τ b = v ∧ ∀ i ∈ Finset.Icc (0:ℕ) b, pre τ i ∉ C)) +
      #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
          pre τ b = v ∧ ∃ i ∈ Finset.Icc (0:ℕ) b, pre τ i ∈ C ∧ (lab (pre τ i) = none ∨
            ∃ y, lab (pre τ i) = some y ∧ y ∈ v))) +
      #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
          pre τ b = v ∧ ∃ k ∈ Finset.Icc (0:ℕ) b, pre τ (b - k) ∈ F C lab x \ clean (F C lab x) v)) := by
    exact_mod_cast hmiss
  linarith

/-- **The singleton term.** -/
lemma term_singleton (C : Finset (Finset α)) (lab : Finset α → Option α) {b R : ℕ} (Js : Finset ℕ)
    {v : Finset α} {x : α} (hv : #v = b)
    (hsing : ∀ u ∈ C, u ⊆ v → ∀ y, lab u = some y → y ∈ v ∨ y = x) :
    term C lab b R Js x v ≤
      ((R + #Js : ℝ) / #Js) * (hP C b v + eP C lab b v + pJ (F C lab x \ clean (F C lab x) v) b 0 v) +
        pJ (F C lab x \ clean (F C lab x) v) b 0 v := by
  unfold term
  have h := eta_le C lab hv hsing
  have h3 : (0 : ℝ) ≤ (R + #Js : ℝ) / #Js := by positivity
  nlinarith

/-- **Ψ at a singleton pivot.** -/
theorem psi_singleton (C : Finset (Finset α)) (lab : Finset α → Option α) {b R : ℕ} (Js : Finset ℕ)
    {K : ℝ} (hK : 0 ≤ K) {v : Finset α} {x : α} (hv : #v = b) (hW : W C lab v = {x}) :
    Ψ C lab b R Js K v ≤
      K * (((R + #Js : ℝ) / #Js) * (hP C b v + eP C lab b v +
          pJ (F C lab x \ clean (F C lab x) v) b 0 v) +
        pJ (F C lab x \ clean (F C lab x) v) b 0 v) := by
  have hsing : ∀ u ∈ C, u ⊆ v → ∀ y, lab u = some y → y ∈ v ∨ y = x := by
    intro u hu huv y hy
    by_cases hyv : y ∈ v
    · left; exact hyv
    · right
      have : y ∈ W C lab v := by
        unfold W; rw [mem_filter]; exact ⟨mem_univ _, hyv, u, hu, huv, hy⟩
      rw [hW, mem_singleton] at this; exact this
  unfold Ψ
  have hg : g C lab v = 0 := by unfold g; rw [hW, card_singleton]; simp
  rw [hW, sum_singleton, hg, add_zero]
  exact mul_le_mul_of_nonneg_left (term_singleton C lab Js hv hsing) hK

/-- A crude bound on each term. -/
lemma term_le (C : Finset (Finset α)) (lab : Finset α → Option α) (b R : ℕ) (Js : Finset ℕ)
    (x : α) (v : Finset α) : term C lab b R Js x v ≤ (R + #Js : ℝ) / #Js + 1 := by
  unfold term
  have h1 := pJ_nonneg (clean (F C lab x) v) b 0 v
  have h2 := pJ_le_one (F C lab x \ clean (F C lab x) v) b 0 v
  have h3 : (0 : ℝ) ≤ (R + #Js : ℝ) / #Js := by positivity
  nlinarith

/-- **Ψ in general.** `Ψ(v) ≤ (K ((R+|Js|)/|Js| + 1) + 1) |W(v)|`. -/
theorem psi_multi (C : Finset (Finset α)) (lab : Finset α → Option α) (b R : ℕ) (Js : Finset ℕ)
    {K : ℝ} (hK : 0 ≤ K) (v : Finset α) :
    Ψ C lab b R Js K v ≤ (K * ((R + #Js : ℝ) / #Js + 1) + 1) * #(W C lab v) := by
  unfold Ψ
  have hsum : ∑ x ∈ W C lab v, term C lab b R Js x v ≤
      ((R + #Js : ℝ) / #Js + 1) * #(W C lab v) := by
    calc ∑ x ∈ W C lab v, term C lab b R Js x v
        ≤ ∑ x ∈ W C lab v, ((R + #Js : ℝ) / #Js + 1) := sum_le_sum (fun x _ => term_le C lab b R Js x v)
      _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
  have hg : g C lab v ≤ #(W C lab v) := by
    unfold g; split_ifs
    · exact le_refl _
    · exact Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left hsum hK
  nlinarith

end PsiSplit

