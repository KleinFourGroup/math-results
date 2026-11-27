import Mathlib

/-!
# The hypergeometric step and Young's inequality (results/extremal_private_witness.md, before (4))

Ground set: a Fintype `α` with `r = card α` points (in the application, the live endpoint `w`).
`D` is a uniform `d`-subset (`D = w ∖ v`, the missing set of the pivot), `p = d / r`.

* `moment`: the factorial moments of the hypergeometric count `|D ∩ I|`,
    `Σ_D C(|D ∩ I|, q) = C(|I|, q) C(r - q, d - q)`,
  and `moment_mul`: `(Σ_D C(|D ∩ I|, q)) C(r, q) = C(|I|, q) C(d, q) C(r, d)`.
* `pair_bound`: if `|I| ≥ 2`, `3 ≤ d ≤ r` and `y = d|I|/r ≤ 3`, then `E (|D ∩ I| - 1)₊ ≥ y² / 16`.
  (Pointwise `(Z - 1)₊ ≥ C(Z,2) - C(Z,3)`, the second and third factorial moments, and for
  `y ≥ 3/2` simply `(Z - 1)₊ ≥ Z - 1`.)
* `pivot_bound`: the first display of the step. For `x ∈ w` let `f x D ∈ [0,1]` vanish unless
  `x ∈ D`, and let `Σ_x f x D ≤ 1 + g D` with `g ≥ 0`. Put `e_x = E f x` (so `e_x = p a_x` with
  `a_x = E(f_x | x ∈ D)`), `V = Σ_x e_x (1 - e_x / p) = Σ_x p a_x (1 - a_x)` and `B = E g`. Then
    `min (1, Σ_x p a_x) ≤ 8 (p + √(V + B))`.
  In the application `f x D = E(Y_x | D, w, J)` and `g D = 1_{|W(v)| ≥ 2} |W(v)|`, so `B = B_w`.
* `pivot_young`: for `m, ε > 0`, `min (1, Σ_x p a_x) ≤ 8p + ε m + (16 / (ε m)) (V + B)`, which is (4)
  with `C_ε = 16 / ε` (the term `8p` is `o(m_z)` on the dyads).
-/

open Finset

namespace HyperPairs

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The `d`-subsets. -/
abbrev lev (α : Type*) [Fintype α] (d : ℕ) : Finset (Finset α) := powersetCard d univ

/-- A `q`-set has `C(r - q, d - q)` supersets of size `d`. -/
lemma card_supersets {P : Finset α} {d : ℕ} (hPd : #P ≤ d) :
    #((lev α d).filter (fun D => P ⊆ D)) = (Fintype.card α - #P).choose (d - #P) := by
  have hbij : #((lev α d).filter (fun D => P ⊆ D)) = #(powersetCard (d - #P) (univ \ P)) := by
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

/-- **Factorial moments** of the hypergeometric count. -/
lemma moment (I : Finset α) {q d : ℕ} (hqd : q ≤ d) :
    ∑ D ∈ lev α d, (#(D ∩ I)).choose q = (#I).choose q * (Fintype.card α - q).choose (d - q) := by
  have h2 : ∀ D ∈ lev α d, (#(D ∩ I)).choose q =
      ∑ P ∈ powersetCard q I, if P ⊆ D then 1 else 0 := by
    intro D _
    rw [← card_powersetCard, ← card_filter]
    congr 1; ext P
    simp only [mem_powersetCard, mem_filter, subset_inter_iff]; tauto
  rw [sum_congr rfl h2, sum_comm]
  have h3 : ∀ P ∈ powersetCard q I,
      (∑ D ∈ lev α d, if P ⊆ D then 1 else 0) = (Fintype.card α - q).choose (d - q) := by
    intro P hP
    have hPq := (mem_powersetCard.mp hP).2
    rw [← card_filter, card_supersets (by rw [hPq]; exact hqd), hPq]
  rw [sum_congr rfl h3, sum_const, card_powersetCard, smul_eq_mul]

lemma moment_mul (I : Finset α) {q d : ℕ} (hqd : q ≤ d) :
    (∑ D ∈ lev α d, (#(D ∩ I)).choose q) * (Fintype.card α).choose q =
      (#I).choose q * d.choose q * (Fintype.card α).choose d := by
  rw [moment I hqd, mul_assoc, mul_comm ((Fintype.card α - q).choose (d - q)),
    ← Nat.choose_mul hqd]
  ring

lemma cast_choose_three (n : ℕ) : ((n.choose 3 : ℕ) : ℝ) = n * (n - 1) * (n - 2) / 6 := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n <;> norm_num [Nat.choose]
  · have h : n.choose 3 * 3 = n.choose 2 * (n - 2) := Nat.choose_succ_right_eq n 2
    have h' : ((n.choose 3 : ℕ) : ℝ) * 3 = ((n.choose 2 : ℕ) : ℝ) * ((n : ℝ) - 2) := by
      have := congrArg (Nat.cast : ℕ → ℝ) h
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hn] at this
      exact_mod_cast this
    rw [Nat.cast_choose_two] at h'
    linarith

/-- Pointwise: `(Z - 1)₊ ≥ C(Z, 2) - C(Z, 3)` for every natural `Z`. -/
lemma pos_part_ge (Z : ℕ) :
    ((Z.choose 2 : ℕ) : ℝ) - ((Z.choose 3 : ℕ) : ℝ) ≤ max ((Z : ℝ) - 1) 0 := by
  rw [Nat.cast_choose_two, cast_choose_three]
  rcases Nat.eq_zero_or_pos Z with rfl | hZ
  · simp
  · have hZ1 : (1:ℝ) ≤ Z := by exact_mod_cast hZ
    rw [max_eq_left (by linarith)]
    have key : 0 ≤ ((Z:ℝ) - 1) * ((Z:ℝ) - 2) * ((Z:ℝ) - 3) := by
      rcases (show Z = 1 ∨ Z = 2 ∨ 3 ≤ Z by omega) with h | h | h
      · subst h; norm_num
      · subst h; norm_num
      · have : (3:ℝ) ≤ Z := by exact_mod_cast h
        apply mul_nonneg (mul_nonneg _ _) _ <;> linarith
    linarith [key]

/-- The real arithmetic of `pair_bound`. -/
lemma pair_alg {R I D T S1 S2 S3 Sm : ℝ} (hD : 3 ≤ D) (hDR : D ≤ R) (hI : 2 ≤ I)
    (hy : D * I ≤ 3 * R) (hT : 0 < T) (E1 : S1 * R = I * D * T)
    (E2 : S2 * (R * (R - 1) / 2) = I * (I - 1) / 2 * (D * (D - 1) / 2) * T)
    (E3 : S3 * (R * (R - 1) * (R - 2) / 6) =
      I * (I - 1) * (I - 2) / 6 * (D * (D - 1) * (D - 2) / 6) * T)
    (h1 : S1 - T ≤ Sm) (h2 : S2 - S3 ≤ Sm) :
    (D * I / R) ^ 2 * T ≤ 16 * Sm := by
  have hR : 0 < R := by linarith
  have hR1 : 0 < R - 1 := by linarith
  have hR2 : 0 < R - 2 := by linarith
  have hRne : R ≠ 0 := hR.ne'
  have hR1ne : R - 1 ≠ 0 := hR1.ne'
  have hR2ne : R - 2 ≠ 0 := hR2.ne'
  obtain ⟨y, hy_def⟩ : ∃ y, y = D * I / R := ⟨_, rfl⟩
  rw [← hy_def]
  have hy0 : 0 ≤ y := by rw [hy_def]; apply div_nonneg _ hR.le; nlinarith
  have hy3 : y ≤ 3 := by rw [hy_def, div_le_iff₀ hR]; linarith
  have hS1 : S1 = T * y := by
    have : S1 = I * D * T / R := eq_div_of_mul_eq hRne E1
    rw [this, hy_def]; field_simp
  by_cases hsmall : y ≤ 3 / 2
  · -- second and third factorial moments
    obtain ⟨W, hW⟩ : ∃ W, W = I * (I - 1) * D * (D - 1) * T / (R * (R - 1)) := ⟨_, rfl⟩
    obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (I - 2) * (D - 2) / (R - 2) := ⟨_, rfl⟩
    have hS2 : S2 = W / 2 := by
      have : S2 = (I * (I - 1) / 2 * (D * (D - 1) / 2) * T) / (R * (R - 1) / 2) :=
        eq_div_of_mul_eq (by positivity) E2
      rw [this, hW]; field_simp
    have hS3 : S3 = W * ρ / 6 := by
      have : S3 = (I * (I - 1) * (I - 2) / 6 * (D * (D - 1) * (D - 2) / 6) * T) /
          (R * (R - 1) * (R - 2) / 6) :=
        eq_div_of_mul_eq (ne_of_gt (div_pos (mul_pos (mul_pos hR hR1) hR2) (by norm_num))) E3
      rw [this, hW, hρ]; field_simp
    have hW0 : 0 ≤ W := by
      rw [hW]; apply div_nonneg _ (mul_pos hR hR1).le
      apply mul_nonneg _ hT.le
      apply mul_nonneg (mul_nonneg (mul_nonneg _ _) _) _ <;> linarith
    have hρy : ρ ≤ y := by
      rw [hρ, hy_def, div_le_iff₀ hR2, div_mul_eq_mul_div, le_div_iff₀ hR]
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ I) (by linarith : (0:ℝ) ≤ R - D),
        mul_nonneg hR.le (by linarith : (0:ℝ) ≤ D - 2)]
    have hS23 : W / 4 ≤ S2 - S3 := by
      rw [hS2, hS3]
      have : W * ρ ≤ W * (3 / 2) := mul_le_mul_of_nonneg_left (by linarith) hW0
      linarith
    have hWy : y ^ 2 * T ≤ 4 * W := by
      have key : 4 * W - y ^ 2 * T =
          T * D * I * (4 * (I - 1) * (D - 1) * R - D * I * (R - 1)) / (R ^ 2 * (R - 1)) := by
        rw [hW, hy_def]; field_simp
      have hnn : 0 ≤ T * D * I * (4 * (I - 1) * (D - 1) * R - D * I * (R - 1)) /
          (R ^ 2 * (R - 1)) := by
        apply div_nonneg _ (by positivity)
        apply mul_nonneg (mul_nonneg (mul_nonneg hT.le (by linarith)) (by linarith))
        have ha : (0:ℝ) ≤ I - 2 := by linarith
        have hb : (0:ℝ) ≤ R * (D - 2) + D := by nlinarith
        have hc : (0:ℝ) ≤ D * (R - 1) := by nlinarith
        nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ I) hb, mul_nonneg ha hc, mul_nonneg ha hb]
      linarith
    linarith
  · push_neg at hsmall
    have hq : y ^ 2 ≤ 16 * (y - 1) := by
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ y - 3 / 2) (by linarith : (0:ℝ) ≤ 3 - y)]
    have : y ^ 2 * T ≤ 16 * (y - 1) * T := mul_le_mul_of_nonneg_right hq hT.le
    rw [hS1] at h1
    nlinarith

/-- **The hypergeometric pair bound.** If `|I| ≥ 2`, `3 ≤ d ≤ r` and `y = d|I|/r ≤ 3`, then
`Σ_D (|D ∩ I| - 1)₊ ≥ (y² / 16) C(r, d)`, i.e. `E (|D ∩ I| - 1)₊ ≥ y² / 16`. -/
theorem pair_bound (I : Finset α) (hI : 2 ≤ #I) {d : ℕ} (hd : 3 ≤ d)
    (hdr : d ≤ Fintype.card α) (hy : (d : ℝ) * #I ≤ 3 * Fintype.card α) :
    ((d : ℝ) * #I / Fintype.card α) ^ 2 * (((Fintype.card α).choose d : ℕ) : ℝ) ≤
      16 * ∑ D ∈ lev α d, max (((#(D ∩ I) : ℕ) : ℝ) - 1) 0 := by
  have hr3 : 3 ≤ Fintype.card α := le_trans hd hdr
  have E1 := moment_mul I (q := 1) (d := d) (by omega)
  have E2 := moment_mul I (q := 2) (d := d) (by omega)
  have E3 := moment_mul I (q := 3) (d := d) (by omega)
  simp only [Nat.choose_one_right] at E1
  apply pair_alg (S1 := ∑ D ∈ lev α d, ((#(D ∩ I) : ℕ) : ℝ))
    (S2 := ∑ D ∈ lev α d, (((#(D ∩ I)).choose 2 : ℕ) : ℝ))
    (S3 := ∑ D ∈ lev α d, (((#(D ∩ I)).choose 3 : ℕ) : ℝ))
  · exact_mod_cast hd
  · exact_mod_cast hdr
  · exact_mod_cast hI
  · exact hy
  · exact_mod_cast Nat.choose_pos hdr
  · exact_mod_cast E1
  · have := congrArg (Nat.cast : ℕ → ℝ) E2
    push_cast at this
    rw [Nat.cast_choose_two, Nat.cast_choose_two, Nat.cast_choose_two] at this
    exact this
  · have := congrArg (Nat.cast : ℕ → ℝ) E3
    push_cast at this
    rw [cast_choose_three, cast_choose_three, cast_choose_three] at this
    exact this
  · have hcard : (((Fintype.card α).choose d : ℕ) : ℝ) = ∑ D ∈ lev α d, (1:ℝ) := by
      rw [sum_const, card_powersetCard, card_univ, nsmul_eq_mul, mul_one]
    rw [hcard, ← sum_sub_distrib]
    apply sum_le_sum; intro D _; exact le_max_left _ _
  · rw [← sum_sub_distrib]
    apply sum_le_sum; intro D _
    exact pos_part_ge _

/-! ## The pivot inequality -/

/-- The mean of `φ` over uniform `d`-subsets. -/
noncomputable def ex (d : ℕ) (φ : Finset α → ℝ) : ℝ :=
  (∑ D ∈ lev α d, φ D) / (((Fintype.card α).choose d : ℕ) : ℝ)

/-- `P(x ∈ D) = d / r`. -/
lemma sum_mem (x : α) {d : ℕ} (hd : 1 ≤ d) (hdr : d ≤ Fintype.card α) :
    ∑ D ∈ lev α d, (if x ∈ D then (1:ℝ) else 0) =
      ((d : ℝ) / Fintype.card α) * (((Fintype.card α).choose d : ℕ) : ℝ) := by
  have h1 : ∑ D ∈ lev α d, (if x ∈ D then (1:ℝ) else 0) =
      ((#((lev α d).filter (fun D => {x} ⊆ D)) : ℕ) : ℝ) := by
    rw [card_filter]; push_cast
    apply sum_congr rfl; intro D _; simp [singleton_subset_iff]
  rw [h1, card_supersets (by simpa using hd), card_singleton]
  have h2 := Nat.choose_mul (n := Fintype.card α) (k := d) (s := 1) hd
  simp only [Nat.choose_one_right] at h2
  have h3 : (((Fintype.card α).choose d : ℕ) : ℝ) * d =
      (Fintype.card α : ℝ) * (((Fintype.card α - 1).choose (d - 1) : ℕ) : ℝ) := by
    exact_mod_cast h2
  have hr : (0:ℝ) < Fintype.card α := by exact_mod_cast (show 0 < Fintype.card α by omega)
  field_simp
  linarith

lemma ex_nonneg {d : ℕ} (φ : Finset α → ℝ) (h : ∀ D ∈ lev α d, 0 ≤ φ D) : 0 ≤ ex d φ := by
  unfold ex; apply div_nonneg (sum_nonneg h); positivity

/-- `E f ≤ P(x ∈ D) = p` when `0 ≤ f ≤ 1` vanishes off `x ∈ D`. -/
lemma ex_le_p {d : ℕ} (hd : 1 ≤ d) (hdr : d ≤ Fintype.card α) (φ : Finset α → ℝ) (x : α)
    (h1 : ∀ D ∈ lev α d, φ D ≤ 1) (hD : ∀ D ∈ lev α d, x ∉ D → φ D = 0) :
    ex d φ ≤ (d : ℝ) / Fintype.card α := by
  unfold ex
  have hT : (0:ℝ) < (((Fintype.card α).choose d : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos hdr
  rw [div_le_iff₀ hT, ← sum_mem x hd hdr]
  apply sum_le_sum; intro D hDm
  split_ifs with hx
  · exact h1 D hDm
  · rw [hD D hDm hx]

/-- **The pivot inequality** (first display of the hypergeometric step):
`min (1, Σ_x p a_x) ≤ 8 (p + √(V + B))`, where `e_x = E f_x = p a_x`, `V = Σ_x e_x (1 - e_x / p)`
and `B = E g`. -/
theorem pivot_bound {d : ℕ} (hd : 3 ≤ d) (hdr : d ≤ Fintype.card α)
    (f : α → Finset α → ℝ) (g : Finset α → ℝ)
    (hf0 : ∀ x, ∀ D ∈ lev α d, 0 ≤ f x D) (hf1 : ∀ x, ∀ D ∈ lev α d, f x D ≤ 1)
    (hfD : ∀ x, ∀ D ∈ lev α d, x ∉ D → f x D = 0)
    (hsum : ∀ D ∈ lev α d, ∑ x, f x D ≤ 1 + g D) (hg : ∀ D ∈ lev α d, 0 ≤ g D) :
    min 1 (∑ x, ex d (f x)) ≤
      8 * ((d : ℝ) / Fintype.card α + Real.sqrt
        (∑ x, ex d (f x) * (1 - ex d (f x) / ((d : ℝ) / Fintype.card α)) + ex d g)) := by
  have hr : (0:ℝ) < Fintype.card α := by exact_mod_cast (show 0 < Fintype.card α by omega)
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = (((Fintype.card α).choose d : ℕ) : ℝ) := ⟨_, rfl⟩
  have hTpos : 0 < T := by rw [hT]; exact_mod_cast Nat.choose_pos hdr
  have hTne : T ≠ 0 := hTpos.ne'
  have he0 : ∀ x, 0 ≤ ex d (f x) := fun x => ex_nonneg (f x) (hf0 x)
  have hep : ∀ x, ex d (f x) ≤ (d : ℝ) / Fintype.card α :=
    fun x => ex_le_p (by omega) hdr (f x) x (hf1 x) (hfD x)
  have hB0 : 0 ≤ ex d g := ex_nonneg g hg
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (d : ℝ) / Fintype.card α := ⟨_, rfl⟩
  have hp0 : 0 < p := by rw [hp]; apply div_pos _ hr; exact_mod_cast (show 0 < d by omega)
  obtain ⟨e, he⟩ : ∃ e : α → ℝ, e = fun x => ex d (f x) := ⟨_, rfl⟩
  have hex : ∀ x, ex d (f x) = e x := fun x => by rw [he]
  obtain ⟨B, hB⟩ : ∃ B, B = ex d g := ⟨_, rfl⟩
  simp only [hex, ← hp, ← hB] at he0 hep hB0 ⊢
  obtain ⟨V, hV⟩ : ∃ V, V = ∑ x, e x * (1 - e x / p) := ⟨_, rfl⟩
  rw [← hV]
  -- sums over the d-sets
  have hsumf : ∀ x, ∑ D ∈ lev α d, f x D = T * e x := by
    intro x; rw [← hex, ex, ← hT]; field_simp
  have hsumg : ∑ D ∈ lev α d, g D = T * B := by rw [hB, ex, ← hT]; field_simp
  have hmem : ∀ x, ∑ D ∈ lev α d, (if x ∈ D then (1:ℝ) else 0) = p * T := by
    intro x; rw [sum_mem x (by omega) hdr, hp, hT]
  have hfle : ∀ x, ∀ D ∈ lev α d, f x D ≤ if x ∈ D then 1 else 0 := by
    intro x D hD; split_ifs with h
    · exact hf1 x D hD
    · rw [hfD x D hD h]
  have hterm : ∀ x, 0 ≤ e x * (1 - e x / p) := by
    intro x; apply mul_nonneg (he0 x)
    rw [sub_nonneg, div_le_one hp0]; exact hep x
  have hV0 : 0 ≤ V := by rw [hV]; exact sum_nonneg (fun x _ => hterm x)
  by_cases hVB : 1 ≤ V + B
  · have hs : 1 ≤ Real.sqrt (V + B) := by
      rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hVB
    have := min_le_left (1:ℝ) (∑ x, e x)
    linarith
  push_neg at hVB
  obtain ⟨I, hIdef⟩ : ∃ I : Finset α, I = univ.filter (fun x => p / 2 ≤ e x) := ⟨_, rfl⟩
  -- labels with small conditional mean cost at most 2V
  have hA : ∑ x ∈ univ.filter (fun x => ¬ p / 2 ≤ e x), e x ≤ 2 * V := by
    calc ∑ x ∈ univ.filter (fun x => ¬ p / 2 ≤ e x), e x
        ≤ ∑ x ∈ univ.filter (fun x => ¬ p / 2 ≤ e x), 2 * (e x * (1 - e x / p)) := by
          apply sum_le_sum; intro x hx
          simp only [mem_filter, mem_univ, true_and, not_le] at hx
          obtain ⟨a, ha⟩ : ∃ a, a = e x / p := ⟨_, rfl⟩
          have hea : e x = p * a := by rw [ha]; field_simp
          rw [← ha, hea]
          have ha1 : a < 1 / 2 := by
            rw [ha, div_lt_iff₀ hp0]; linarith
          have ha0 : 0 ≤ a := by rw [ha]; exact div_nonneg (he0 x) hp0.le
          nlinarith [mul_nonneg (mul_nonneg hp0.le ha0) (by linarith : (0:ℝ) ≤ 1 - 2 * a)]
      _ ≤ ∑ x, 2 * (e x * (1 - e x / p)) := by
          apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          intro x _ _; linarith [hterm x]
      _ = 2 * V := by rw [← mul_sum, hV]
  -- labels with large conditional mean: the missing mass costs at most 2V
  have hB' : ∑ x ∈ I, (p - e x) ≤ 2 * V := by
    calc ∑ x ∈ I, (p - e x) ≤ ∑ x ∈ I, 2 * (e x * (1 - e x / p)) := by
          apply sum_le_sum; intro x hx
          rw [hIdef] at hx
          simp only [mem_filter, mem_univ, true_and] at hx
          obtain ⟨a, ha⟩ : ∃ a, a = e x / p := ⟨_, rfl⟩
          have hea : e x = p * a := by rw [ha]; field_simp
          rw [← ha, hea]
          have ha1 : 1 / 2 ≤ a := by rw [ha, le_div_iff₀ hp0]; linarith
          have ha2 : a ≤ 1 := by rw [ha, div_le_one hp0]; exact hep x
          nlinarith [mul_nonneg (mul_nonneg hp0.le (by linarith : (0:ℝ) ≤ 1 - a))
            (by linarith : (0:ℝ) ≤ 2 * a - 1)]
      _ ≤ ∑ x, 2 * (e x * (1 - e x / p)) := by
          apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
          intro x _ _; linarith [hterm x]
      _ = 2 * V := by rw [← mul_sum, hV]
  -- the count Z = |D ∩ I|
  have hZ : ∀ D : Finset α, ((#(D ∩ I) : ℕ) : ℝ) = ∑ x ∈ I, if x ∈ D then (1:ℝ) else 0 := by
    intro D
    rw [inter_comm, ← filter_mem_eq_inter, card_filter]
    simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have hpt : ∀ D ∈ lev α d, max (((#(D ∩ I) : ℕ) : ℝ) - 1) 0 ≤
      (((#(D ∩ I) : ℕ) : ℝ) - ∑ x ∈ I, f x D) + g D := by
    intro D hD
    have h1 : ∑ x ∈ I, f x D ≤ ((#(D ∩ I) : ℕ) : ℝ) := by
      rw [hZ]; exact sum_le_sum (fun x _ => hfle x D hD)
    have h2 : ∑ x ∈ I, f x D ≤ 1 + g D :=
      le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => hf0 x D hD))
        (hsum D hD)
    have h3 := hg D hD
    exact max_le (by linarith) (by linarith)
  have hsumZ : ∑ D ∈ lev α d, ((#(D ∩ I) : ℕ) : ℝ) = p * #I * T := by
    simp only [hZ]
    rw [sum_comm]
    simp only [hmem]
    rw [sum_const, nsmul_eq_mul]; ring
  have hsumIf : ∑ D ∈ lev α d, ∑ x ∈ I, f x D = T * ∑ x ∈ I, e x := by
    rw [sum_comm]; simp only [hsumf]; rw [mul_sum]
  have hsI : ∑ x ∈ I, (p - e x) = p * #I - ∑ x ∈ I, e x := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]; ring
  have hDbound : ∑ D ∈ lev α d, max (((#(D ∩ I) : ℕ) : ℝ) - 1) 0 ≤ T * (2 * V + B) := by
    calc _ ≤ ∑ D ∈ lev α d, ((((#(D ∩ I) : ℕ) : ℝ) - ∑ x ∈ I, f x D) + g D) := sum_le_sum hpt
      _ = p * #I * T - T * ∑ x ∈ I, e x + T * B := by
          rw [sum_add_distrib, sum_sub_distrib, hsumZ, hsumIf, hsumg]
      _ ≤ T * (2 * V + B) := by
          have h := mul_le_mul_of_nonneg_left hB' hTpos.le
          rw [hsI] at h
          linarith
  -- the expected number y = p|I| is at most 3
  have hIe1 : ∑ x ∈ I, e x ≤ 1 + B := by
    have : T * ∑ x ∈ I, e x ≤ T * (1 + B) := by
      rw [← hsumIf]
      calc ∑ D ∈ lev α d, ∑ x ∈ I, f x D ≤ ∑ D ∈ lev α d, (1 + g D) := by
            apply sum_le_sum; intro D hD
            exact le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
              (fun x _ _ => hf0 x D hD)) (hsum D hD)
        _ = T * (1 + B) := by
            rw [sum_add_distrib, sum_const, hsumg, card_powersetCard, card_univ, nsmul_eq_mul,
              ← hT]
            ring
    exact le_of_mul_le_mul_left this hTpos
  have hyI : p * #I ≤ 1 + B + 2 * V := by linarith [hB', hsI]
  have hIe : ∑ x ∈ I, e x ≤ p * #I := by
    calc ∑ x ∈ I, e x ≤ ∑ x ∈ I, p := sum_le_sum (fun x _ => hep x)
      _ = p * #I := by rw [sum_const, nsmul_eq_mul]; ring
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt (V + B) := ⟨_, rfl⟩
  rw [← hs]
  have hs0 : 0 ≤ s := by rw [hs]; exact Real.sqrt_nonneg _
  have hs2 : s ^ 2 = V + B := by rw [hs]; exact Real.sq_sqrt (by linarith)
  have hyI2 : p * #I ≤ p + 6 * s := by
    rcases Nat.lt_or_ge (#I) 2 with hI1 | hI2
    · have : (#I : ℝ) ≤ 1 := by exact_mod_cast (by omega : #I ≤ 1)
      nlinarith
    · have hy3 : (d : ℝ) * #I ≤ 3 * Fintype.card α := by
        have : p * #I ≤ 3 := by linarith
        rw [hp, div_mul_eq_mul_div, div_le_iff₀ hr] at this; linarith
      have hpb := pair_bound I hI2 hd hdr hy3
      rw [← hT] at hpb
      have h16 : (p * #I) ^ 2 * T ≤ 16 * (T * (2 * V + B)) := by
        rw [hp, div_mul_eq_mul_div]
        linarith [hpb, hDbound]
      have h36 : (p * #I) ^ 2 ≤ 36 * s ^ 2 := by
        have : (p * #I) ^ 2 * T ≤ (36 * s ^ 2) * T := by rw [hs2]; nlinarith
        exact le_of_mul_le_mul_right this hTpos
      have hpI0 : 0 ≤ p * #I := by positivity
      nlinarith [sq_nonneg (p * #I - 6 * s), sq_nonneg (p * #I + 6 * s)]
  have hVs : 2 * V ≤ 2 * s := by
    have hs1 : s ≤ 1 := by rw [hs, Real.sqrt_le_one]; linarith
    nlinarith [mul_nonneg hs0 (by linarith : (0:ℝ) ≤ 1 - s)]
  have hsplit := sum_filter_add_sum_filter_not univ (fun x => p / 2 ≤ e x) e
  calc min 1 (∑ x, e x) ≤ ∑ x, e x := min_le_right _ _
    _ = ∑ x ∈ I, e x + ∑ x ∈ univ.filter (fun x => ¬ p / 2 ≤ e x), e x := by
        rw [hIdef]; exact hsplit.symm
    _ ≤ (p + 6 * s) + 2 * s := by linarith [hIe, hyI2, hA, hVs]
    _ ≤ 8 * (p + s) := by linarith

/-- **Inequality (4)** (Young): for `m, ε > 0`,
`min (1, Σ_x p a_x) ≤ 8 p + ε m + (16 / (ε m)) (V + B)`. -/
theorem pivot_young {d : ℕ} (hd : 3 ≤ d) (hdr : d ≤ Fintype.card α)
    (f : α → Finset α → ℝ) (g : Finset α → ℝ)
    (hf0 : ∀ x, ∀ D ∈ lev α d, 0 ≤ f x D) (hf1 : ∀ x, ∀ D ∈ lev α d, f x D ≤ 1)
    (hfD : ∀ x, ∀ D ∈ lev α d, x ∉ D → f x D = 0)
    (hsum : ∀ D ∈ lev α d, ∑ x, f x D ≤ 1 + g D) (hg : ∀ D ∈ lev α d, 0 ≤ g D)
    {m ε : ℝ} (hm : 0 < m) (hε : 0 < ε) :
    min 1 (∑ x, ex d (f x)) ≤
      8 * ((d : ℝ) / Fintype.card α) + ε * m + 16 / (ε * m) *
        (∑ x, ex d (f x) * (1 - ex d (f x) / ((d : ℝ) / Fintype.card α)) + ex d g) := by
  have h := pivot_bound hd hdr f g hf0 hf1 hfD hsum hg
  have hp0 : (0:ℝ) < (d : ℝ) / Fintype.card α :=
    div_pos (by exact_mod_cast (by omega : 0 < d))
      (by exact_mod_cast (by omega : 0 < Fintype.card α))
  have hX0 : 0 ≤ ∑ x, ex d (f x) * (1 - ex d (f x) / ((d : ℝ) / Fintype.card α)) + ex d g := by
    apply add_nonneg _ (ex_nonneg g hg)
    apply sum_nonneg; intro x _
    apply mul_nonneg (ex_nonneg (f x) (hf0 x))
    rw [sub_nonneg, div_le_one hp0]
    exact ex_le_p (by omega) hdr (f x) x (hf1 x) (hfD x)
  obtain ⟨X, hX⟩ : ∃ X, X = ∑ x, ex d (f x) * (1 - ex d (f x) / ((d : ℝ) / Fintype.card α)) +
      ex d g := ⟨_, rfl⟩
  rw [← hX] at h hX0 ⊢
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt X := ⟨_, rfl⟩
  rw [← hs] at h
  have hs2 : s ^ 2 = X := by rw [hs]; exact Real.sq_sqrt hX0
  have hem : 0 < ε * m := mul_pos hε hm
  have hemne : ε * m ≠ 0 := hem.ne'
  have key : 8 * s ≤ ε * m + 16 / (ε * m) * X := by
    rw [← hs2, ← sub_nonneg]
    have : ε * m + 16 / (ε * m) * s ^ 2 - 8 * s = (ε * m - 4 * s) ^ 2 / (ε * m) := by
      field_simp; ring
    rw [this]; positivity
  linarith

end HyperPairs

