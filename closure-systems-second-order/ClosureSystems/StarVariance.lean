import Mathlib

/-!
# The variance bound on a star, without spectral theory (results/extremal_private_witness.md, (3))

Ground set: a Fintype `β` with `N = card β` points (in the application, `β = w ∖ {x}` for a live
endpoint `w` and a label `x`, so `N = |w| - 1`). Level `j` is the family of `j`-subsets.

* `dn g A = Σ_{x ∉ A} g (A ∪ {x})` and `upf f B = Σ_{y ∈ B} f (B ∖ {y})` are the unnormalized down and
  up operators. They are adjoint between consecutive levels (`adjoint`) and satisfy the commutation
  relation `dn (upf f) A - upf (dn f) A = (N - 2|A|) f A` (`comm`).
* `down_bound`: for `g` of mean zero on level `j+1`, `‖dn g‖² ≤ j (N-j-1) ‖g‖²` (sums over levels).
  This is proved by induction on `j` from `comm`, `adjoint` and Cauchy–Schwarz alone.
* `avgUp M h A` is the average of `h` over the `M`-supersets of `A`.
  `avgUp_contract`: on mean-zero functions, averaging from level `M` down to level `ℓ` contracts the
  mean square by the factor `ℓ / M`.
* `star_variance`: if `0 ≤ h ≤ 1` on level `M` and `f = avgUp M h` on level `ℓ < M`, then
    Var_ℓ(f) ≤ (ℓ / (M - ℓ)) · E_ℓ[f (1 - f)].

In the extremal proof, `f(D) = E[Y_x | D]` is the conditional chance of the label bit given the
pivot, `h` is the same chance after the first `s` deletions, `M - ℓ = s`, and `ℓ = d - 1`; the
bound is (3) with the constant `(d-1)/s`, which is at most 12 on a dyad. The written proof asserted
a spectral gap `s/(d+s-1)` for an up-down walk by path coupling; this file proves the variance
inequality that the gap was used for.
-/

open Finset

namespace StarVariance

variable {β : Type*} [Fintype β] [DecidableEq β]

/-- The `j`-subsets. -/
abbrev lev (β : Type*) [Fintype β] (j : ℕ) : Finset (Finset β) := powersetCard j univ

/-- The level-`j` pairing `Σ_{|A| = j} g A · f A`. -/
def S (j : ℕ) (g f : Finset β → ℝ) : ℝ := ∑ A ∈ lev β j, g A * f A

/-- The unnormalized down operator. -/
def dn (g : Finset β → ℝ) (A : Finset β) : ℝ := ∑ x ∈ univ \ A, g (insert x A)

/-- The unnormalized up operator. -/
def upf (f : Finset β → ℝ) (B : Finset β) : ℝ := ∑ y ∈ B, f (B.erase y)

lemma S_comm (j : ℕ) (g f : Finset β → ℝ) : S j g f = S j f g := by
  unfold S; apply sum_congr rfl; intro A _; ring

lemma S_self_nonneg (j : ℕ) (g : Finset β → ℝ) : 0 ≤ S j g g := by
  unfold S; apply sum_nonneg; intro A _; exact mul_self_nonneg _

/-- **The commutation relation** `dn ∘ upf - upf ∘ dn = (N - 2|A|)`. -/
theorem comm (f : Finset β → ℝ) (A : Finset β) :
    dn (upf f) A - upf (dn f) A = ((Fintype.card β : ℝ) - 2 * #A) * f A := by
  unfold dn upf
  have h1 : ∑ x ∈ univ \ A, ∑ y ∈ insert x A, f ((insert x A).erase y) =
      ∑ x ∈ univ \ A, (f A + ∑ y ∈ A, f (insert x (A.erase y))) := by
    apply sum_congr rfl; intro x hx
    have hxA : x ∉ A := (mem_sdiff.mp hx).2
    rw [sum_insert hxA, erase_insert hxA]
    congr 1
    apply sum_congr rfl; intro y hy
    have hxy : x ≠ y := fun h => hxA (h ▸ hy)
    rw [erase_insert_of_ne hxy]
  have h2 : ∑ y ∈ A, ∑ x ∈ univ \ A.erase y, f (insert x (A.erase y)) =
      ∑ y ∈ A, (f A + ∑ x ∈ univ \ A, f (insert x (A.erase y))) := by
    apply sum_congr rfl; intro y hy
    have hset : univ \ A.erase y = insert y (univ \ A) := by
      ext z; simp only [mem_sdiff, mem_univ, true_and, mem_erase, mem_insert]
      constructor
      · intro h; by_cases hz : z = y
        · left; exact hz
        · right; intro hzA; exact h ⟨hz, hzA⟩
      · rintro (rfl | h) ⟨hne, hz⟩
        · exact hne rfl
        · exact h hz
    have hyn : y ∉ univ \ A := fun h => (mem_sdiff.mp h).2 hy
    rw [hset, sum_insert hyn, insert_erase hy]
  rw [h1, h2, sum_add_distrib, sum_add_distrib, sum_const, sum_const, sum_comm (s := univ \ A)]
  rw [card_univ_sdiff]
  simp only [nsmul_eq_mul]
  have hA : #A ≤ Fintype.card β := card_le_univ A
  push_cast [hA]
  ring

/-- **Adjointness** between levels `j` and `j+1`. -/
theorem adjoint (j : ℕ) (g f : Finset β → ℝ) :
    S j (dn g) f = S (j + 1) g (upf f) := by
  unfold S dn upf
  simp only [sum_mul, mul_sum]
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun p _ => ⟨insert p.2 p.1, p.2⟩) (fun q _ => ⟨q.1.erase q.2, q.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨A, x⟩ hp
    simp only [mem_sigma, mem_powersetCard, subset_univ, true_and, mem_sdiff, mem_univ] at hp ⊢
    exact ⟨by rw [card_insert_of_notMem hp.2, hp.1], mem_insert_self x A⟩
  · rintro ⟨B, y⟩ hq
    simp only [mem_sigma, mem_powersetCard, subset_univ, true_and, mem_sdiff, mem_univ] at hq ⊢
    refine ⟨by rw [card_erase_of_mem hq.2, hq.1]; rfl, notMem_erase y B⟩
  · rintro ⟨A, x⟩ hp
    simp only [mem_sigma, mem_sdiff, mem_univ, true_and] at hp
    simp only [erase_insert hp.2]
  · rintro ⟨B, y⟩ hq
    simp only [mem_sigma] at hq
    simp only [insert_erase hq.2]
  · rintro ⟨A, x⟩ hp
    simp only [mem_sigma, mem_sdiff, mem_univ, true_and] at hp
    simp only [erase_insert hp.2]

/-- `dn` maps mean-zero functions to mean-zero functions. -/
lemma mean_dn (j : ℕ) (g : Finset β → ℝ) :
    S j (dn g) (fun _ => 1) = (j + 1) * S (j + 1) g (fun _ => 1) := by
  rw [adjoint]
  unfold S upf
  rw [mul_sum]
  apply sum_congr rfl; intro B hB
  rw [sum_const, (mem_powersetCard.mp hB).2, nsmul_eq_mul]; push_cast; ring

/-- **The down bound.** For `g` of mean zero on level `j+1` (with `j+1 ≤ N`),
`‖dn g‖²_j ≤ j (N - j - 1) ‖g‖²_{j+1}`. -/
theorem down_bound : ∀ (j : ℕ), j + 1 ≤ Fintype.card β → ∀ g : Finset β → ℝ,
    S (j + 1) g (fun _ => 1) = 0 →
    S j (dn g) (dn g) ≤ j * ((Fintype.card β : ℝ) - j - 1) * S (j + 1) g g := by
  intro j
  induction j with
  | zero =>
    intro _ g hg
    have h := mean_dn 0 g
    rw [hg, mul_zero] at h
    have : S 0 (dn g) (dn g) = 0 := by
      unfold S at h ⊢
      simp only [lev, powersetCard_zero, sum_singleton, mul_one] at h ⊢
      rw [h, mul_zero]
    rw [this]; simp
  | succ j ih =>
    intro hjN g hg
    set N : ℝ := ((Fintype.card β : ℕ) : ℝ)
    set f := dn g with hf
    have hfmean : S (j + 1) f (fun _ => 1) = 0 := by
      rw [hf, mean_dn, hg, mul_zero]
    -- ‖upf f‖² ≤ (j+1)(N-j-2) ‖f‖²
    have hup : S (j + 2) (upf f) (upf f) ≤ (j + 1) * (N - j - 2) * S (j + 1) f f := by
      have e1 : S (j + 2) (upf f) (upf f) = S (j + 1) (dn (upf f)) f := by
        rw [adjoint, S_comm]
      have e2 : S (j + 1) (dn (upf f)) f =
          S (j + 1) (upf (dn f)) f + (N - 2 * (j + 1)) * S (j + 1) f f := by
        unfold S
        rw [mul_sum, ← sum_add_distrib]
        apply sum_congr rfl; intro A hA
        have hc := comm f A
        rw [(mem_powersetCard.mp hA).2] at hc
        push_cast at hc
        have : dn (upf f) A = upf (dn f) A + (N - 2 * (j + 1)) * f A := by linarith
        rw [this]; ring
      have e3 : S (j + 1) (upf (dn f)) f = S j (dn f) (dn f) := by
        rw [S_comm, ← adjoint]
      have hih := ih (by omega) f hfmean
      rw [e1, e2, e3]
      push_cast at hih
      nlinarith [S_self_nonneg (j + 1) f]
    -- Cauchy–Schwarz
    have hcs : S (j + 1) f f ^ 2 ≤ S (j + 2) g g * S (j + 2) (upf f) (upf f) := by
      have e : S (j + 1) f f = S (j + 2) g (upf f) := by rw [hf, adjoint]
      rw [e]
      unfold S
      have := sum_mul_sq_le_sq_mul_sq (lev β (j + 2)) g (upf f)
      simpa only [sq] using this
    have hgg := S_self_nonneg (j + 2) g
    have hff := S_self_nonneg (j + 1) f
    have hc : (0:ℝ) ≤ (j + 1) * (N - j - 2) := by
      have : (j : ℝ) + 2 ≤ N := by simp only [N]; exact_mod_cast hjN
      nlinarith
    have key : S (j + 1) f f ^ 2 ≤ ((j + 1) * (N - j - 2) * S (j + 2) g g) * S (j + 1) f f := by
      calc S (j + 1) f f ^ 2 ≤ S (j + 2) g g * S (j + 2) (upf f) (upf f) := hcs
        _ ≤ S (j + 2) g g * ((j + 1) * (N - j - 2) * S (j + 1) f f) :=
            mul_le_mul_of_nonneg_left hup hgg
        _ = _ := by ring
    rcases eq_or_lt_of_le hff with h0 | hpos
    · rw [← h0]; push_cast; nlinarith
    · have := le_of_mul_le_mul_right (by nlinarith : S (j + 1) f f * S (j + 1) f f ≤
          ((j + 1) * (N - j - 2) * S (j + 2) g g) * S (j + 1) f f) hpos
      push_cast
      linarith

/-! ## Normalized averages -/

/-- Average of `h` over the `M`-supersets of `A`. -/
noncomputable def avgUp (M : ℕ) (h : Finset β → ℝ) (A : Finset β) : ℝ :=
  (∑ B ∈ (lev β M).filter (fun B => A ⊆ B), h B) / ((Fintype.card β - #A).choose (M - #A) : ℕ)

/-- Mean over level `j`. -/
noncomputable def E (j : ℕ) (g : Finset β → ℝ) : ℝ := S j g (fun _ => 1) / ((Fintype.card β).choose j)

/-- Mean square over level `j`. -/
noncomputable def Q (j : ℕ) (g : Finset β → ℝ) : ℝ := S j g g / ((Fintype.card β).choose j)

lemma card_lev (j : ℕ) : #(lev β j) = (Fintype.card β).choose j := by
  rw [card_powersetCard, card_univ]

/-- An `ℓ`-set has `C(N-ℓ, M-ℓ)` supersets of size `M`. -/
lemma card_supersets {A : Finset β} {M : ℕ} (hAM : #A ≤ M) :
    #((lev β M).filter (fun B => A ⊆ B)) = (Fintype.card β - #A).choose (M - #A) := by
  have hbij : #((lev β M).filter (fun B => A ⊆ B)) = #(powersetCard (M - #A) (univ \ A)) := by
    apply card_nbij' (fun B => B \ A) (fun C => A ∪ C)
    · intro B hB
      simp only [coe_filter, mem_powersetCard, subset_univ, true_and, Set.mem_setOf_eq] at hB
      simp only [mem_coe, mem_powersetCard]
      refine ⟨fun x hx => by simp [(mem_sdiff.mp hx).2], ?_⟩
      have := card_sdiff_add_card_eq_card hB.2; omega
    · intro C hC
      simp only [mem_coe, mem_powersetCard] at hC
      simp only [coe_filter, mem_powersetCard, subset_univ, true_and, Set.mem_setOf_eq]
      have hdisj : Disjoint A C := by
        rw [disjoint_left]; intro x hxA hxC; exact (mem_sdiff.mp (hC.1 hxC)).2 hxA
      refine ⟨by rw [card_union_of_disjoint hdisj, hC.2]; omega, subset_union_left⟩
    · intro B hB
      simp only [coe_filter, mem_powersetCard, subset_univ, true_and, Set.mem_setOf_eq] at hB
      simp only [union_sdiff_of_subset hB.2]
    · intro C hC
      simp only [mem_coe, mem_powersetCard] at hC
      ext x; simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨h | h, hx⟩
        · exact absurd h hx
        · exact h
      · intro hx; exact ⟨Or.inr hx, (mem_sdiff.mp (hC.1 hx)).2⟩
  rw [hbij, card_powersetCard, card_univ_sdiff]

/-- On level `M` itself, the average over supersets is the function. -/
lemma avgUp_self {M : ℕ} (h : Finset β → ℝ) {A : Finset β} (hA : #A = M) : avgUp M h A = h A := by
  unfold avgUp
  have hset : (lev β M).filter (fun B => A ⊆ B) = {A} := by
    ext B; simp only [mem_filter, mem_powersetCard, subset_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨hB, hAB⟩; exact (eq_of_subset_of_card_le hAB (by omega)).symm
    · rintro rfl; exact ⟨hA, Subset.rfl⟩
  rw [hset, sum_singleton, hA, Nat.sub_self, Nat.choose_zero_right]; simp

/-- **One step down.** For `|A| = ℓ < M ≤ N`, the average over `M`-supersets of `A` is the average,
over the `N - ℓ` points `x ∉ A`, of the average over `M`-supersets of `A ∪ {x}`. -/
lemma avgUp_step {M : ℕ} (hMN : M ≤ Fintype.card β) (h : Finset β → ℝ) {A : Finset β}
    (hAM : #A < M) :
    avgUp M h A = dn (avgUp M h) A / ((Fintype.card β : ℝ) - #A) := by
  set N := Fintype.card β with hN
  set ℓ := #A with hℓ
  have hAN : ℓ < N := lt_of_lt_of_le hAM hMN
  -- the double count Σ_{x ∉ A} Σ_{B ⊇ A + x} h B = (M - ℓ) Σ_{B ⊇ A} h B
  have hdouble : ∑ x ∈ univ \ A, ∑ B ∈ (lev β M).filter (fun B => insert x A ⊆ B), h B =
      ((M - ℓ : ℕ) : ℝ) * ∑ B ∈ (lev β M).filter (fun B => A ⊆ B), h B := by
    rw [sum_comm' (t' := (lev β M).filter (fun B => A ⊆ B)) (s' := fun B => B \ A)]
    · rw [mul_sum]; apply sum_congr rfl; intro B hB
      simp only [mem_filter, mem_powersetCard, subset_univ, true_and] at hB
      rw [sum_const, nsmul_eq_mul]
      have hc : #(B \ A) = M - ℓ := by
        have := card_sdiff_add_card_eq_card hB.2; omega
      rw [hc]
    · intro x B
      simp only [mem_sdiff, mem_univ, true_and, mem_filter, mem_powersetCard, subset_univ,
        insert_subset_iff]
      constructor
      · rintro ⟨hxA, hB, hxB, hAB⟩; exact ⟨⟨hxB, hxA⟩, hB, hAB⟩
      · rintro ⟨⟨hxB, hxA⟩, hB, hAB⟩; exact ⟨hxA, hB, hxB, hAB⟩
  unfold avgUp dn
  have hcard_ins : ∀ x ∈ univ \ A, #(insert x A) = ℓ + 1 := by
    intro x hx; rw [card_insert_of_notMem (mem_sdiff.mp hx).2]
  beta_reduce
  have hR : ∑ x ∈ univ \ A, (∑ B ∈ (lev β M).filter (fun B => insert x A ⊆ B), h B) /
      (((N - #(insert x A)).choose (M - #(insert x A)) : ℕ) : ℝ) =
      (∑ x ∈ univ \ A, ∑ B ∈ (lev β M).filter (fun B => insert x A ⊆ B), h B) /
      (((N - (ℓ + 1)).choose (M - (ℓ + 1)) : ℕ) : ℝ) := by
    rw [sum_div]; apply sum_congr rfl; intro x hx; rw [hcard_ins x hx]
  rw [hR, hdouble]
  -- binomial identity: C(N-ℓ-1, M-ℓ-1) (N-ℓ) = C(N-ℓ, M-ℓ) (M-ℓ)
  have hbin : ((N - (ℓ + 1)).choose (M - (ℓ + 1)) : ℝ) * ((N : ℝ) - ℓ) =
      ((N - ℓ).choose (M - ℓ) : ℝ) * ((M - ℓ : ℕ) : ℝ) := by
    have e := Nat.add_one_mul_choose_eq (N - ℓ - 1) (M - ℓ - 1)
    rw [show N - ℓ - 1 + 1 = N - ℓ by omega, show M - ℓ - 1 + 1 = M - ℓ by omega] at e
    rw [show N - (ℓ + 1) = N - ℓ - 1 by omega, show M - (ℓ + 1) = M - ℓ - 1 by omega]
    have e' : ((N - ℓ : ℕ) : ℝ) * ((N - ℓ - 1).choose (M - ℓ - 1) : ℝ) =
        ((N - ℓ).choose (M - ℓ) : ℝ) * ((M - ℓ : ℕ) : ℝ) := by exact_mod_cast e
    rw [Nat.cast_sub hAN.le] at e'
    linarith
  have hpos1 : (0:ℝ) < ((N - ℓ).choose (M - ℓ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hpos2 : (0:ℝ) < ((N - (ℓ + 1)).choose (M - (ℓ + 1)) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hpos3 : (0:ℝ) < (N : ℝ) - ℓ := by
    have : (ℓ : ℝ) < N := by exact_mod_cast hAN
    linarith
  have hpos4 : (0:ℝ) < ((M - ℓ : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M - ℓ)
  set T := ∑ B ∈ (lev β M).filter (fun B => A ⊆ B), h B
  calc T / (((N - ℓ).choose (M - ℓ) : ℕ) : ℝ)
      = (((M - ℓ : ℕ) : ℝ) * T) / ((((N - ℓ).choose (M - ℓ) : ℕ) : ℝ) * ((M - ℓ : ℕ) : ℝ)) := by
        field_simp
    _ = (((M - ℓ : ℕ) : ℝ) * T) / ((((N - (ℓ + 1)).choose (M - (ℓ + 1)) : ℕ) : ℝ) * ((N : ℝ) - ℓ)) := by
        rw [hbin]
    _ = _ := by rw [div_div]

/-- Means are preserved by one normalized step down. -/
lemma E_step {ℓ : ℕ} (hℓN : ℓ < Fintype.card β) (g : Finset β → ℝ) :
    E ℓ (fun A => dn g A / ((Fintype.card β : ℝ) - #A)) = E (ℓ + 1) g := by
  have hdiv : S ℓ (fun A => dn g A / ((Fintype.card β : ℝ) - #A)) (fun _ => 1) =
      S ℓ (dn g) (fun _ => 1) / ((Fintype.card β : ℝ) - ℓ) := by
    unfold S; rw [sum_div]; apply sum_congr rfl; intro A hA
    beta_reduce
    rw [(mem_powersetCard.mp hA).2]; ring
  unfold E
  rw [hdiv, mean_dn]
  have hb' : (((Fintype.card β).choose (ℓ + 1) : ℕ) : ℝ) * (ℓ + 1) =
      (((Fintype.card β).choose ℓ : ℕ) : ℝ) * ((Fintype.card β : ℝ) - ℓ) := by
    have h' := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq (Fintype.card β) ℓ)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hℓN.le, Nat.cast_add, Nat.cast_one] at h'
    exact h'
  have h1 : (0:ℝ) < (((Fintype.card β).choose ℓ : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos hℓN.le
  have h2 : (0:ℝ) < (((Fintype.card β).choose (ℓ + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos hℓN
  have h3 : (0:ℝ) < (Fintype.card β : ℝ) - ℓ := by
    have : (ℓ : ℝ) < Fintype.card β := (by exact_mod_cast hℓN)
    linarith
  push_cast
  rw [div_div, div_eq_div_iff (by positivity) h2.ne']
  linear_combination (S (ℓ + 1) g (fun _ => 1)) * hb'

lemma E_congr {j : ℕ} {g g' : Finset β → ℝ} (h : ∀ A ∈ lev β j, g A = g' A) : E j g = E j g' := by
  unfold E S; congr 1; apply sum_congr rfl; intro A hA; rw [h A hA]

lemma Q_congr {j : ℕ} {g g' : Finset β → ℝ} (h : ∀ A ∈ lev β j, g A = g' A) : Q j g = Q j g' := by
  unfold Q S; congr 1; apply sum_congr rfl; intro A hA; rw [h A hA]

/-- Averaging over supersets preserves the mean. -/
lemma E_avgUp {M : ℕ} (hMN : M ≤ Fintype.card β) (h : Finset β → ℝ) :
    ∀ k, k ≤ M → E (M - k) (avgUp M h) = E M h := by
  intro k
  induction k with
  | zero => intro _; simp only [Nat.sub_zero]; exact E_congr (fun A hA =>
      avgUp_self h (mem_powersetCard.mp hA).2)
  | succ k ih =>
    intro hk
    have hℓ : M - (k + 1) < Fintype.card β := by omega
    rw [← ih (by omega)]
    rw [show M - k = M - (k + 1) + 1 by omega]
    rw [← E_step hℓ]
    apply E_congr; intro A hA
    exact avgUp_step hMN h (by rw [(mem_powersetCard.mp hA).2]; omega)

/-- **Contraction.** On mean-zero functions, averaging from level `M` down to level `ℓ`
contracts the mean square by `ℓ / M`. -/
lemma avgUp_contract {M : ℕ} (hMN : M ≤ Fintype.card β) (h : Finset β → ℝ) (hmean : E M h = 0) :
    ∀ k, k ≤ M → Q (M - k) (avgUp M h) * M ≤ (M - k : ℕ) * Q M h := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [Nat.sub_zero]
    rw [Q_congr (fun A hA => avgUp_self h (mem_powersetCard.mp hA).2)]
    apply le_of_eq; ring
  | succ k ih =>
    intro hk
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = M - (k + 1) := ⟨_, rfl⟩
    have hℓM : ℓ + 1 = M - k := by omega
    have hℓN : ℓ < Fintype.card β := by omega
    rw [← hℓ]
    have hgmean : S (ℓ + 1) (avgUp M h) (fun _ => 1) = 0 := by
      have := E_avgUp hMN h k (by omega)
      rw [← hℓM, hmean] at this
      unfold E at this
      have hpos : (0:ℝ) < (((Fintype.card β).choose (ℓ + 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega)
      rwa [div_eq_zero_iff, or_iff_left hpos.ne'] at this
    have hdb := down_bound ℓ (by omega) (avgUp M h) hgmean
    have ihk := ih (by omega)
    rw [← hℓM] at ihk
    have hstepf : ∀ A ∈ lev β ℓ, avgUp M h A * avgUp M h A =
        dn (avgUp M h) A * dn (avgUp M h) A / ((Fintype.card β : ℝ) - ℓ) ^ 2 := by
      intro A hA
      have hA' := (mem_powersetCard.mp hA).2
      rw [avgUp_step hMN h (by omega : #A < M), hA', div_mul_div_comm, sq]
    have hQ : Q ℓ (avgUp M h) = S ℓ (dn (avgUp M h)) (dn (avgUp M h)) /
        (((Fintype.card β : ℝ) - ℓ) ^ 2 * (((Fintype.card β).choose ℓ : ℕ) : ℝ)) := by
      unfold Q S
      rw [sum_congr rfl hstepf, ← sum_div, div_div]
    have hb' : (((Fintype.card β).choose (ℓ + 1) : ℕ) : ℝ) * (ℓ + 1) =
        (((Fintype.card β).choose ℓ : ℕ) : ℝ) * ((Fintype.card β : ℝ) - ℓ) := by
      have h' := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq (Fintype.card β) ℓ)
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hℓN.le, Nat.cast_add, Nat.cast_one] at h'
      exact h'
    have h1 : (0:ℝ) < (((Fintype.card β).choose ℓ : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_pos hℓN.le
    have h2 : (0:ℝ) < (((Fintype.card β).choose (ℓ + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_pos hℓN
    have h3 : (0:ℝ) < (Fintype.card β : ℝ) - ℓ := by
      have : (ℓ : ℝ) < Fintype.card β := (by exact_mod_cast hℓN)
      linarith
    have hS1 := S_self_nonneg (ℓ + 1) (avgUp M h)
    have hc0 : (((Fintype.card β).choose ℓ : ℕ) : ℝ) =
        (((Fintype.card β).choose (ℓ + 1) : ℕ) : ℝ) * (ℓ + 1) / ((Fintype.card β : ℝ) - ℓ) := by
      rw [eq_div_iff h3.ne']; linarith [hb']
    -- Q ℓ g ≤ ℓ/(ℓ+1) · Q (ℓ+1) g
    have hstep : Q ℓ (avgUp M h) * (ℓ + 1) ≤ ℓ * Q (ℓ + 1) (avgUp M h) := by
      rw [hQ]
      unfold Q
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have hNl : (Fintype.card β : ℝ) - ℓ - 1 ≤ (Fintype.card β : ℝ) - ℓ := by linarith
      have hl0 : (0:ℝ) ≤ ℓ := by positivity
      calc S ℓ (dn (avgUp M h)) (dn (avgUp M h)) * (ℓ + 1)
          ≤ ℓ * ((Fintype.card β : ℝ) - ℓ - 1) * S (ℓ + 1) (avgUp M h) (avgUp M h) * (ℓ + 1) :=
            mul_le_mul_of_nonneg_right hdb (by positivity)
        _ ≤ ℓ * ((Fintype.card β : ℝ) - ℓ) * S (ℓ + 1) (avgUp M h) (avgUp M h) * (ℓ + 1) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            apply mul_le_mul_of_nonneg_right _ hS1
            exact mul_le_mul_of_nonneg_left hNl hl0
        _ = ℓ * (S (ℓ + 1) (avgUp M h) (avgUp M h) /
              (((Fintype.card β).choose (ℓ + 1) : ℕ) : ℝ)) *
              (((Fintype.card β : ℝ) - ℓ) ^ 2 * (((Fintype.card β).choose ℓ : ℕ) : ℝ)) := by
            rw [hc0]; field_simp
    have hMpos : (0:ℝ) < M := by exact_mod_cast (by omega : 0 < M)
    have hl0 : (0:ℝ) ≤ ℓ := by positivity
    have hl1 : (0:ℝ) < ℓ + 1 := by positivity
    push_cast at ihk
    have key : Q ℓ (avgUp M h) * M * (ℓ + 1) ≤ ℓ * Q M h * (ℓ + 1) := by
      calc Q ℓ (avgUp M h) * M * (ℓ + 1) = (Q ℓ (avgUp M h) * (ℓ + 1)) * M := by ring
        _ ≤ (ℓ * Q (ℓ + 1) (avgUp M h)) * M := mul_le_mul_of_nonneg_right hstep hMpos.le
        _ = ℓ * (Q (ℓ + 1) (avgUp M h) * M) := by ring
        _ ≤ ℓ * ((ℓ + 1) * Q M h) := mul_le_mul_of_nonneg_left ihk hl0
        _ = ℓ * Q M h * (ℓ + 1) := by ring
    exact le_of_mul_le_mul_right key hl1

/-! ## The variance bound -/

lemma E_const (j : ℕ) (hj : j ≤ Fintype.card β) (c : ℝ) : E j (fun _ : Finset β => c) = c := by
  unfold E S
  rw [sum_const, card_lev, nsmul_eq_mul]
  have : (0:ℝ) < (Fintype.card β).choose j := by exact_mod_cast Nat.choose_pos hj
  field_simp

lemma E_sub_const (j : ℕ) (hj : j ≤ Fintype.card β) (g : Finset β → ℝ) (c : ℝ) :
    E j (fun A => g A - c) = E j g - c := by
  have h1 : E j (fun A => g A - c) = E j g - E j (fun _ : Finset β => c) := by
    unfold E S; rw [← sub_div]; congr 1; rw [← sum_sub_distrib]
    apply sum_congr rfl; intro A _; ring
  rw [h1, E_const j hj]

lemma Q_sub_const (j : ℕ) (hj : j ≤ Fintype.card β) (g : Finset β → ℝ) (c : ℝ) :
    Q j (fun A => g A - c) = Q j g - 2 * c * E j g + c ^ 2 := by
  have hpos : (0:ℝ) < (((Fintype.card β).choose j : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos hj
  unfold Q E S
  have e : ∑ A ∈ lev β j, (g A - c) * (g A - c) =
      ∑ A ∈ lev β j, (g A * g A - 2 * c * (g A * 1) + c ^ 2) := by
    apply sum_congr rfl; intro A _; ring
  rw [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_lev, nsmul_eq_mul]
  field_simp

/-- `avgUp` commutes with subtracting a constant. -/
lemma avgUp_sub_const {M : ℕ} (hMN : M ≤ Fintype.card β) (h : Finset β → ℝ) (c : ℝ)
    {A : Finset β} (hAM : #A ≤ M) :
    avgUp M (fun B => h B - c) A = avgUp M h A - c := by
  unfold avgUp
  rw [sum_sub_distrib, sum_const, card_supersets hAM, nsmul_eq_mul, sub_div]
  have : (0:ℝ) < ((Fintype.card β - #A).choose (M - #A) : ℕ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  field_simp

/-- **The star variance bound.** If `0 ≤ h ≤ 1` on level `M` and `f` is its average over
`M`-supersets, then on level `ℓ < M ≤ N`: `Var_ℓ f ≤ (ℓ / (M - ℓ)) · E_ℓ [f (1 - f)]`. -/
theorem star_variance {M ℓ : ℕ} (hMN : M ≤ Fintype.card β) (hℓM : ℓ < M) (h : Finset β → ℝ)
    (h0 : ∀ B ∈ lev β M, 0 ≤ h B) (h1 : ∀ B ∈ lev β M, h B ≤ 1) :
    Q ℓ (fun A => avgUp M h A - E ℓ (avgUp M h)) ≤
      (ℓ / (M - ℓ : ℝ)) * E ℓ (fun A => avgUp M h A * (1 - avgUp M h A)) := by
  set N := Fintype.card β
  set f := avgUp M h with hf
  set μ := E M h with hμ
  have hℓN : ℓ ≤ N := by omega
  have hEf : E ℓ f = μ := by
    have := E_avgUp hMN h (M - ℓ) (by omega)
    rwa [show M - (M - ℓ) = ℓ by omega] at this
  -- the centred function and its contraction
  set ht : Finset β → ℝ := fun B => h B - μ with hht
  have htmean : E M ht = 0 := by rw [hht, E_sub_const M hMN, sub_self]
  have hcon := avgUp_contract hMN ht htmean (M - ℓ) (by omega)
  rw [show M - (M - ℓ) = ℓ by omega] at hcon
  have hft : Q ℓ (avgUp M ht) = Q ℓ (fun A => f A - μ) := by
    apply Q_congr; intro A hA
    exact avgUp_sub_const hMN h μ (by rw [(mem_powersetCard.mp hA).2]; omega)
  rw [hft] at hcon
  -- Var f := Q ℓ (f - μ); E f(1-f) = μ - μ² - Var f; Q M ht ≤ μ - μ²
  set V := Q ℓ (fun A => f A - μ) with hV
  have hQf : Q ℓ f = V + μ ^ 2 := by
    rw [hV, Q_sub_const ℓ hℓN, hEf]; ring
  have hEf1 : E ℓ (fun A => f A * (1 - f A)) = μ - (V + μ ^ 2) := by
    have : E ℓ (fun A => f A * (1 - f A)) = E ℓ f - Q ℓ f := by
      unfold E Q S; rw [← sub_div]; congr 1; rw [← sum_sub_distrib]
      apply sum_congr rfl; intro A _; ring
    rw [this, hEf, hQf]
  have hQht : Q M ht ≤ μ - μ ^ 2 := by
    rw [hht, Q_sub_const M hMN, ← hμ]
    have : Q M h ≤ μ := by
      unfold Q
      rw [hμ]; unfold E
      gcongr
      unfold S; apply sum_le_sum; intro B hB
      have := h0 B hB; have := h1 B hB; nlinarith
    linarith
  have hVnn : 0 ≤ V := by rw [hV]; unfold Q; apply div_nonneg (S_self_nonneg _ _); positivity
  rw [hEf, ← hV, hEf1]
  push_cast at hcon
  have hMpos : (0:ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hgap : (0:ℝ) < (M : ℝ) - ℓ := by
    have : (ℓ : ℝ) < M := by exact_mod_cast hℓM
    linarith
  -- V * M ≤ ℓ * Q M ht ≤ ℓ (μ - μ²); so V (M - ℓ) ≤ ℓ (μ - μ² - V)
  rw [div_mul_eq_mul_div, le_div_iff₀ hgap]
  have hℓnn : (0:ℝ) ≤ ℓ := by positivity
  nlinarith

/-- **Inequality (3) in total-variance form.** With `a = E_ℓ f` and `Var(Y | D) = f (1 - f)` for a bit
`Y` whose conditional chance given the pivot is `f`, `a (1 - a) ≤ (M / (M - ℓ)) · E_ℓ [f (1 - f)]`.
In the application `ℓ = d - 1`, `M - ℓ = s`, so the constant is `(d + s - 1) / s`, the inverse of
the spectral gap asserted in the written proof. -/
theorem star_total {M ℓ : ℕ} (hMN : M ≤ Fintype.card β) (hℓM : ℓ < M) (h : Finset β → ℝ)
    (h0 : ∀ B ∈ lev β M, 0 ≤ h B) (h1 : ∀ B ∈ lev β M, h B ≤ 1) :
    E ℓ (avgUp M h) * (1 - E ℓ (avgUp M h)) ≤
      (M / (M - ℓ : ℝ)) * E ℓ (fun A => avgUp M h A * (1 - avgUp M h A)) := by
  have hv := star_variance hMN hℓM h h0 h1
  have hℓN : ℓ ≤ Fintype.card β := by omega
  rw [Q_sub_const ℓ hℓN (avgUp M h) (E ℓ (avgUp M h))] at hv
  have hE : E ℓ (fun A => avgUp M h A * (1 - avgUp M h A)) =
      E ℓ (avgUp M h) - Q ℓ (avgUp M h) := by
    unfold E Q S; rw [← sub_div]; congr 1; rw [← sum_sub_distrib]
    apply sum_congr rfl; intro A _; ring
  rw [hE] at hv ⊢
  have hgap : (0:ℝ) < (M : ℝ) - ℓ := by
    have : (ℓ : ℝ) < M := by exact_mod_cast hℓM
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hgap] at hv ⊢
  nlinarith [hv]

end StarVariance

