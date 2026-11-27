import ClosureSystems.T1Closure.Basic

/-! # T1 closure systems, part: TheoremB

Theorem B (conditional), Propositions I.3 and I.4, the asymmetry lower bound, Corollary I.5.

Split from the single file Research/T1Closure.lean on 2026-11-14 (scripts/split_t1closure.py); the parts form a linear import chain, and Research/T1Closure.lean keeps the theorem index. -/

open Finset

namespace Davis

/-! ## Theorem B in Lean, with the upper half of Alekseev's theorem as a hypothesis

`AlekseevUpper` : for every `k ≥ 1`, eventually `N m ^ k ≤ 2 ^ ((k + 1) * C(m, ⌊m/2⌋))`, i.e.
`log₂ N(m) ≤ (1 + 1/k)·C(m, ⌊m/2⌋)` for all large `m` — the upper half of Alekseev's theorem
`log₂ N(m) ~ C(m, ⌊m/2⌋)` (only `k = 48` is used). Under it, `asymptotic_of_alekseev` gives
`L n / M n → 1` and `n! · a n / M n → 1`, i.e. almost all closure systems are T1, and `a(n) ~ M(n)/n!`.
Quantitatively, for large `n` both `|L/M − 1|` and `|n!·a/M − 1|` are at most `1/n`.
-/

section asymp
open Filter Topology

lemma choose_mid_ratio (m : ℕ) (hm : 4 ≤ m) :
    5 * m.choose (m / 2) ≤ 3 * (m + 1).choose ((m + 1) / 2) := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
  · have h1 : (2 * k) / 2 = k := by omega
    have h2 : (2 * k + 1) / 2 = k := by omega
    rw [h1, h2]
    have e := Nat.choose_mul_succ_eq (2 * k) k
    have e2 : 2 * k + 1 - k = k + 1 := by omega
    rw [e2] at e
    have hk : 5 * (k + 1) ≤ 3 * (2 * k + 1) := by omega
    have : 5 * (2 * k).choose k * (2 * k + 1) ≤ 3 * (2 * k + 1).choose k * (2 * k + 1) := by
      calc 5 * (2 * k).choose k * (2 * k + 1) = (2 * k + 1).choose k * (5 * (k + 1)) := by
            rw [mul_assoc, e]; ring
        _ ≤ (2 * k + 1).choose k * (3 * (2 * k + 1)) := Nat.mul_le_mul_left _ hk
        _ = 3 * (2 * k + 1).choose k * (2 * k + 1) := by ring
    exact Nat.le_of_mul_le_mul_right this (by omega)
  · have h1 : (2 * k + 1) / 2 = k := by omega
    have h2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    rw [h1, h2]
    have e := Nat.choose_mul_succ_eq (2 * k + 1) (k + 1)
    have e2 : 2 * k + 1 + 1 - (k + 1) = k + 1 := by omega
    rw [e2, Nat.choose_symm_half] at e
    have : 5 * (2 * k + 1).choose k * (k + 1) ≤ 3 * (2 * k + 1 + 1).choose (k + 1) * (k + 1) := by
      calc 5 * (2 * k + 1).choose k * (k + 1) = (2 * k + 1).choose k * (5 * (k + 1)) := by ring
        _ ≤ (2 * k + 1).choose k * (3 * (2 * k + 1 + 1)) := Nat.mul_le_mul_left _ (by omega)
        _ = 3 * ((2 * k + 1).choose k * (2 * k + 1 + 1)) := by ring
        _ = 3 * ((2 * k + 1 + 1).choose (k + 1) * (k + 1)) := by rw [e]
        _ = 3 * (2 * k + 1 + 1).choose (k + 1) * (k + 1) := by ring
    exact Nat.le_of_mul_le_mul_right this (by omega)

lemma two_pow_le_succ_mul_choose (n : ℕ) : 2 ^ n ≤ (n + 1) * n.choose (n / 2) := by
  rw [← Nat.sum_range_choose]
  calc ∑ m ∈ range (n + 1), n.choose m ≤ ∑ _m ∈ range (n + 1), n.choose (n / 2) :=
        sum_le_sum fun m _ => Nat.choose_le_middle m n
    _ = (n + 1) * n.choose (n / 2) := by rw [sum_const, card_range, smul_eq_mul]

lemma cube_le_two_pow (n : ℕ) (hn : 25 ≤ n) : 50 * (n + 1) ^ 3 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h3 : (n + 1 + 1) ^ 3 ≤ 2 * (n + 1) ^ 3 := by nlinarith [sq_nonneg (n : ℕ)]
    calc 50 * (n + 1 + 1) ^ 3 ≤ 50 * (2 * (n + 1) ^ 3) := Nat.mul_le_mul_left _ h3
      _ = 2 * (50 * (n + 1) ^ 3) := by ring
      _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left _ ih
      _ = 2 ^ (n + 1) := by ring

lemma sq_le_choose_mid (n : ℕ) (hn : 25 ≤ n) : 50 * (n + 1) ^ 2 ≤ n.choose (n / 2) := by
  have h1 := two_pow_le_succ_mul_choose n
  have h2 := cube_le_two_pow n hn
  have : (n + 1) * (50 * (n + 1) ^ 2) ≤ (n + 1) * n.choose (n / 2) := by
    calc (n + 1) * (50 * (n + 1) ^ 2) = 50 * (n + 1) ^ 3 := by ring
      _ ≤ _ := h2.trans h1
  exact Nat.le_of_mul_le_mul_left this (by omega)

lemma poly_le_two_pow (n : ℕ) (hn : 2 ≤ n) : n * (n.factorial + n ^ 2) ≤ 2 ^ ((n + 1) ^ 2) := by
  have hf := Nat.factorial_le_pow n
  have hs : n ^ 2 ≤ n ^ n := Nat.pow_le_pow_right (by omega) hn
  calc n * (n.factorial + n ^ 2) ≤ n * (2 * n ^ n) := Nat.mul_le_mul_left _ (by omega)
    _ = 2 * n ^ (n + 1) := by ring
    _ ≤ 2 * (2 ^ n) ^ (n + 1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
    _ = 2 ^ (n * (n + 1) + 1) := by rw [← pow_mul]; ring
    _ ≤ 2 ^ ((n + 1) ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

/-- The upper half of Alekseev's theorem: `log₂ N(m) ≤ (1 + 1/k)·C(m, ⌊m/2⌋)` for every `k ≥ 1` and large `m`. -/
def AlekseevUpper : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ᶠ m in atTop, N m ^ k ≤ 2 ^ ((k + 1) * m.choose (m / 2))

lemma key_bound (hA : AlekseevUpper) : ∀ᶠ n in atTop,
    n * ((n.factorial + n ^ 2) * (N (n - 1) * N (n - 2))) ≤ 2 ^ (n.choose (n / 2)) := by
  obtain ⟨m0, hm0⟩ := eventually_atTop.1 (hA 48 (by norm_num))
  refine eventually_atTop.2 ⟨m0 + 25, fun n hn => ?_⟩
  set c := n.choose (n / 2)
  set c1 := (n - 1).choose ((n - 1) / 2)
  set c2 := (n - 2).choose ((n - 2) / 2)
  have r1 : 5 * c1 ≤ 3 * c := by
    have := choose_mid_ratio (n - 1) (by omega)
    rwa [show n - 1 + 1 = n by omega] at this
  have r2 : 5 * c2 ≤ 3 * c1 := by
    have := choose_mid_ratio (n - 2) (by omega)
    rwa [show n - 2 + 1 = n - 1 by omega] at this
  have r : 25 * (c1 + c2) ≤ 24 * c := by omega
  set P := n * (n.factorial + n ^ 2)
  have hP : P ^ 50 ≤ 2 ^ c := by
    calc P ^ 50 ≤ (2 ^ ((n + 1) ^ 2)) ^ 50 := Nat.pow_le_pow_left (poly_le_two_pow n (by omega)) _
      _ = 2 ^ (50 * (n + 1) ^ 2) := by rw [← pow_mul]; ring_nf
      _ ≤ 2 ^ c := Nat.pow_le_pow_right (by norm_num) (sq_le_choose_mid n (by omega))
  have hN1 : N (n - 1) ^ 48 ≤ 2 ^ (49 * c1) := hm0 (n - 1) (by omega)
  have hN2 : N (n - 2) ^ 48 ≤ 2 ^ (49 * c2) := hm0 (n - 2) (by omega)
  have hE : (N (n - 1) * N (n - 2)) ^ 1200 ≤ 2 ^ (1176 * c) := by
    calc (N (n - 1) * N (n - 2)) ^ 1200 = (N (n - 1) ^ 48) ^ 25 * (N (n - 2) ^ 48) ^ 25 := by
          rw [mul_pow, ← pow_mul, ← pow_mul]
      _ ≤ (2 ^ (49 * c1)) ^ 25 * (2 ^ (49 * c2)) ^ 25 :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hN1 _) (Nat.pow_le_pow_left hN2 _)
      _ = 2 ^ (49 * (25 * (c1 + c2))) := by rw [← pow_mul, ← pow_mul, ← pow_add]; ring_nf
      _ ≤ 2 ^ (1176 * c) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have htot : (P * (N (n - 1) * N (n - 2))) ^ 1200 ≤ (2 ^ c) ^ 1200 := by
    calc (P * (N (n - 1) * N (n - 2))) ^ 1200 = (P ^ 50) ^ 24 * (N (n - 1) * N (n - 2)) ^ 1200 := by
          rw [mul_pow, ← pow_mul]
      _ ≤ (2 ^ c) ^ 24 * 2 ^ (1176 * c) := Nat.mul_le_mul (Nat.pow_le_pow_left hP _) hE
      _ = (2 ^ c) ^ 1200 := by rw [← pow_mul, ← pow_mul, ← pow_add]; ring_nf
  have := (Nat.pow_le_pow_iff_left (by norm_num : (1200 : ℕ) ≠ 0)).1 htot
  calc n * ((n.factorial + n ^ 2) * (N (n - 1) * N (n - 2))) = P * (N (n - 1) * N (n - 2)) := by ring
    _ ≤ 2 ^ c := this

lemma L_le_M (n : ℕ) : L n ≤ M n := by
  unfold L M
  refine card_le_card fun F hF => ?_
  simp only [T1Fam, MooreFam, mem_filter, mem_univ, true_and] at hF ⊢
  exact ⟨hF.1, hF.2.1⟩

lemma abs_div_sub_one_le {x y d n : ℕ} (hn : 0 < n) (hy : 0 < y) (h1 : x ≤ y + d) (h2 : y ≤ x + d)
    (hd : n * d ≤ y) : |(x : ℝ) / y - 1| ≤ 1 / n := by
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have key : |(x : ℝ) / y - 1| = |(x : ℝ) - y| / y := by rw [div_sub_one hy'.ne', abs_div, abs_of_pos hy']
  have h1' : (x : ℝ) ≤ y + d := by exact_mod_cast h1
  have h2' : (y : ℝ) ≤ x + d := by exact_mod_cast h2
  have hd' : (n : ℝ) * d ≤ y := by exact_mod_cast hd
  have habs : |(x : ℝ) - y| ≤ d := abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  rw [key, div_le_div_iff₀ hy' hn']
  nlinarith

/-- **Theorem B (conditional on the upper half of Alekseev's theorem).** -/
theorem asymptotic_of_alekseev (hA : AlekseevUpper) :
    Tendsto (fun n => (L n : ℝ) / M n) atTop (𝓝 1) ∧
      Tendsto (fun n => ((n.factorial * a n : ℕ) : ℝ) / M n) atTop (𝓝 1) := by
  have hev : ∀ᶠ n in atTop, |(L n : ℝ) / M n - 1| ≤ 1 / n ∧
      |((n.factorial * a n : ℕ) : ℝ) / M n - 1| ≤ 1 / n := by
    filter_upwards [key_bound hA, eventually_ge_atTop 4] with n hk hn4
    set E := N (n - 1) * N (n - 2)
    set d := (n.factorial + n ^ 2) * E
    have hLc : 2 ^ (n.choose (n / 2)) ≤ L n := two_pow_choose_le_L n (n / 2) (by omega) (by omega)
    have hLM := L_le_M n
    have hM := M_le n (by omega)
    have hA1 := L_le_fact_mul_a n
    have hA2 := fact_mul_a_le n
    have hy : 0 < M n := lt_of_lt_of_le (pow_pos (by norm_num : (0 : ℕ) < 2) _) (hLc.trans hLM)
    have hnn : n * (n - 1) * E ≤ d := by
      have : n * (n - 1) ≤ n.factorial + n ^ 2 := by
        have := Nat.mul_le_mul_left n (Nat.sub_le n 1); nlinarith
      exact Nat.mul_le_mul_right _ this
    have hfE : (n.factorial - 1) * E ≤ d :=
      Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans (Nat.le_add_right _ _))
    have hd : n * d ≤ M n := hk.trans (hLc.trans hLM)
    refine ⟨abs_div_sub_one_le (by omega) hy (hLM.trans (Nat.le_add_right _ _))
        (hM.trans (Nat.add_le_add_left hnn _)) hd,
      abs_div_sub_one_le (by omega) hy (hA2.trans (Nat.add_le_add hLM hfE))
        (hM.trans (Nat.add_le_add hA1 hnn)) hd⟩
  have hz : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hlo : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hz
  have hhi : Tendsto (fun n : ℕ => (1 : ℝ) + 1 / n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hz
  constructor
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [hev] with n h; have := abs_le.1 h.1; linarith
    · filter_upwards [hev] with n h; have := abs_le.1 h.1; linarith
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [hev] with n h; have := abs_le.1 h.2; linarith
    · filter_upwards [hev] with n h; have := abs_le.1 h.2; linarith

end asymp


/-! ## Proposition I.3: |EFam a b| ≥ 2^(3·C(|α| − 2, k)) for k ≥ 2

Plain-language reading of `two_pow_three_choose_le_EFam`: for distinct `a, b` and any `k ≥ 2`, the Moore families
whose point order is exactly `b < a` number at least `2 ^ (3 · C(n − 2, k))`, `n = |α|`. Construction: with
`O = α ∖ {a, b}`, take every subset of `O` of size `< k` in each of the three slices with traces `∅, {b}, {a, b}` on
`{a, b}`, plus arbitrary families `A, B, C` of `k`-subsets of `O` in the three slices, plus `univ`. (For `k = n − 2` the
third slice cannot be recovered, since `{a, b} ∪ O = univ`; hence `k < n − 2`.)
-/

section propI3
variable {α : Type*} [DecidableEq α] [Fintype α]

/-- Membership predicate of the family built from `A, B, C` (`X \ {a, b}` is the part of `X` in `O`). -/
def slPred (a b : α) (k : ℕ) (A B C : Finset (Finset α)) (X : Finset α) : Prop :=
  X = univ ∨
  (a ∉ X ∧ b ∉ X ∧ ((X \ {a, b}).card < k ∨ X \ {a, b} ∈ A)) ∨
  (a ∉ X ∧ b ∈ X ∧ ((X \ {a, b}).card < k ∨ X \ {a, b} ∈ B)) ∨
  (a ∈ X ∧ b ∈ X ∧ ((X \ {a, b}).card < k ∨ X \ {a, b} ∈ C))

instance (a b : α) (k : ℕ) (A B C : Finset (Finset α)) : DecidablePred (slPred a b k A B C) := by
  intro X; unfold slPred; infer_instance

/-- The family built from `A, B, C`. -/
def slFam (a b : α) (k : ℕ) (A B C : Finset (Finset α)) : Finset (Finset α) :=
  univ.filter (slPred a b k A B C)

omit [Fintype α] in
lemma inter_sdiff_pair (X Y : Finset α) (a b : α) :
    (X ∩ Y) \ {a, b} = (X \ {a, b}) ∩ (Y \ {a, b}) := by
  ext x; simp only [mem_sdiff, mem_inter, mem_insert, mem_singleton]; tauto

lemma slPred_low {a b : α} {k : ℕ} {A B C : Finset (Finset α)} {Z : Finset α}
    (hab : a ∈ Z → b ∈ Z) (hc : (Z \ {a, b}).card < k) : slPred a b k A B C Z := by
  by_cases ha : a ∈ Z
  · exact Or.inr (Or.inr (Or.inr ⟨ha, hab ha, Or.inl hc⟩))
  · by_cases hb : b ∈ Z
    · exact Or.inr (Or.inr (Or.inl ⟨ha, hb, Or.inl hc⟩))
    · exact Or.inr (Or.inl ⟨ha, hb, Or.inl hc⟩)

lemma slPred_shape {a b : α} {k : ℕ} {A B C : Finset (Finset α)}
    (hA : ∀ Z ∈ A, Z.card = k) (hB : ∀ Z ∈ B, Z.card = k) (hC : ∀ Z ∈ C, Z.card = k)
    {X : Finset α} (h : slPred a b k A B C X) (hu : X ≠ univ) :
    (a ∈ X → b ∈ X) ∧ (X \ {a, b}).card ≤ k := by
  rcases h with h | ⟨ha, hb, h⟩ | ⟨ha, hb, h⟩ | ⟨ha, hb, h⟩
  · exact absurd h hu
  · refine ⟨fun h' => absurd h' ha, ?_⟩
    rcases h with h | h
    · exact h.le
    · exact (hA _ h).le
  · refine ⟨fun h' => absurd h' ha, ?_⟩
    rcases h with h | h
    · exact h.le
    · exact (hB _ h).le
  · refine ⟨fun _ => hb, ?_⟩
    rcases h with h | h
    · exact h.le
    · exact (hC _ h).le

lemma slPred_inter {a b : α} {k : ℕ} {A B C : Finset (Finset α)}
    (hA : ∀ Z ∈ A, Z.card = k) (hB : ∀ Z ∈ B, Z.card = k) (hC : ∀ Z ∈ C, Z.card = k)
    {X Y : Finset α} (hX : slPred a b k A B C X) (hY : slPred a b k A B C Y) :
    slPred a b k A B C (X ∩ Y) := by
  by_cases hXu : X = univ
  · rw [hXu, univ_inter]; exact hY
  by_cases hYu : Y = univ
  · rw [hYu, inter_univ]; exact hX
  obtain ⟨hXab, hXc⟩ := slPred_shape hA hB hC hX hXu
  obtain ⟨hYab, hYc⟩ := slPred_shape hA hB hC hY hYu
  by_cases hlow : ((X ∩ Y) \ {a, b}).card < k
  · refine slPred_low (fun h => ?_) hlow
    rw [mem_inter] at h ⊢
    exact ⟨hXab h.1, hYab h.2⟩
  · -- the parts in `O` coincide, and then `X ∩ Y` is `X` or `Y`
    rw [inter_sdiff_pair] at hlow
    have h1 : X \ {a, b} ∩ (Y \ {a, b}) = X \ {a, b} :=
      eq_of_subset_of_card_le inter_subset_left (by omega)
    have h2 : X \ {a, b} ∩ (Y \ {a, b}) = Y \ {a, b} :=
      eq_of_subset_of_card_le inter_subset_right (by omega)
    have hXY : X \ {a, b} = Y \ {a, b} := h1.symm.trans h2
    have sub : ∀ {U V : Finset α}, U \ {a, b} = V \ {a, b} → (a ∈ U → a ∈ V) → (b ∈ U → b ∈ V) → U ⊆ V := by
      intro U V hUV ha hb x hx
      by_cases hxa : x = a
      · subst hxa; exact ha hx
      by_cases hxb : x = b
      · subst hxb; exact hb hx
      have : x ∈ U \ {a, b} := by simp [hx, hxa, hxb]
      rw [hUV] at this
      exact (mem_sdiff.1 this).1
    by_cases hc : (a ∈ X → a ∈ Y) ∧ (b ∈ X → b ∈ Y)
    · rw [inter_eq_left.2 (sub hXY hc.1 hc.2)]; exact hX
    · have hc' : (a ∈ Y → a ∈ X) ∧ (b ∈ Y → b ∈ X) := by
        by_cases ha1 : a ∈ X <;> by_cases ha2 : a ∈ Y <;> by_cases hb1 : b ∈ X <;>
          by_cases hb2 : b ∈ Y <;> simp_all
      rw [inter_eq_right.2 (sub hXY.symm hc'.1 hc'.2)]; exact hY

theorem slFam_mem_EFam {a b : α} (hab : a ≠ b) {k : ℕ} (hk : 2 ≤ k) {A B C : Finset (Finset α)}
    (hA : ∀ Z ∈ A, Z.card = k) (hB : ∀ Z ∈ B, Z.card = k) (hC : ∀ Z ∈ C, Z.card = k) :
    slFam a b k A B C ∈ EFam a b := by
  have mem : ∀ X, X ∈ slFam a b k A B C ↔ slPred a b k A B C X := fun X => by simp [slFam]
  simp only [EFam, mem_filter, mem_univ, true_and]
  refine ⟨?_, (mem _).2 (Or.inl rfl), (mem _).2 (slPred_low (fun h => absurd h (notMem_empty a)) (by simp; omega)),
    ?_, ?_, (mem _).2 (slPred_low (fun _ => mem_insert_of_mem (mem_singleton_self b)) (by simp; omega))⟩
  · intro X hX Y hY
    exact (mem _).2 (slPred_inter hA hB hC ((mem _).1 hX) ((mem _).1 hY))
  · intro z hz
    refine (mem _).2 (slPred_low (fun h => absurd (mem_singleton.1 h).symm hz) ?_)
    calc ({z} \ {a, b} : Finset α).card ≤ ({z} : Finset α).card := card_le_card sdiff_subset
      _ = 1 := card_singleton z
      _ < k := by omega
  · intro h
    rcases (mem _).1 h with h | ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩
    · have : b ∈ ({a} : Finset α) := h ▸ mem_univ b
      exact hab (mem_singleton.1 this).symm
    · exact h (mem_singleton_self a)
    · exact hab (mem_singleton.1 h).symm
    · exact hab (mem_singleton.1 h).symm

/-- **Proposition I.3.** -/
theorem two_pow_three_choose_le_EFam (a b : α) (hab : a ≠ b) (k : ℕ) (hk : 2 ≤ k)
    (hkn : k < Fintype.card α - 2) :
    2 ^ (3 * (Fintype.card α - 2).choose k) ≤ (EFam a b).card := by
  set O : Finset α := univ \ {a, b} with hO
  have hOc : O.card = Fintype.card α - 2 := by
    rw [hO, card_sdiff_of_subset (subset_univ _), card_univ, card_pair hab]
  set Lk := O.powersetCard k with hLk
  have hLcard : ∀ Z ∈ Lk, Z.card = k := fun Z hZ => (mem_powersetCard.1 hZ).2
  have hLsub : ∀ Z ∈ Lk, a ∉ Z ∧ b ∉ Z := by
    intro Z hZ
    have h := (mem_powersetCard.1 hZ).1
    exact ⟨fun h' => by simpa [hO] using h h', fun h' => by simpa [hO] using h h'⟩
  have hLsd : ∀ Z ∈ Lk, Z \ {a, b} = Z := by
    intro Z hZ; obtain ⟨ha, hb⟩ := hLsub Z hZ
    ext x; simp only [mem_sdiff, mem_insert, mem_singleton]
    constructor
    · exact fun h => h.1
    · intro hx; exact ⟨hx, by rintro (rfl | rfl) <;> contradiction⟩
  set D := Lk.powerset ×ˢ Lk.powerset ×ˢ Lk.powerset with hD
  have hDcard : D.card = 2 ^ (3 * (Fintype.card α - 2).choose k) := by
    rw [hD, card_product, card_product, card_powerset, card_powersetCard, hOc]; ring
  rw [← hDcard]
  refine card_le_card_of_injOn (fun p => slFam a b k p.1 p.2.1 p.2.2) ?_ ?_
  · intro p hp
    simp only [hD, coe_product, Set.mem_prod, mem_coe, mem_powerset] at hp
    exact slFam_mem_EFam hab hk (fun Z hZ => hLcard Z (hp.1 hZ)) (fun Z hZ => hLcard Z (hp.2.1 hZ))
      (fun Z hZ => hLcard Z (hp.2.2 hZ))
  · intro p hp q hq h
    simp only [hD, coe_product, Set.mem_prod, mem_coe, mem_powerset] at hp hq
    simp only at h
    have mem : ∀ (A B C : Finset (Finset α)) X, X ∈ slFam a b k A B C ↔ slPred a b k A B C X :=
      fun A B C X => by simp [slFam]
    -- generic recovery: for `Z ∈ Lk`, a set of shape `T ∪ Z` (T a fixed trace) lies in the family iff `Z` is in the
    -- corresponding slice family
    have neU : ∀ Z ∈ Lk, ∀ T : Finset α, b ∉ T → T ∪ Z ≠ univ := by
      intro Z hZ T hT h'
      have : b ∈ T ∪ Z := h' ▸ mem_univ b
      rcases mem_union.1 this with h1 | h1
      · exact hT h1
      · exact (hLsub Z hZ).2 h1
    have sd1 : ∀ Z ∈ Lk, insert b Z \ {a, b} = Z := by
      intro Z hZ; obtain ⟨ha, hb⟩ := hLsub Z hZ
      ext x; simp only [mem_sdiff, mem_insert, mem_singleton]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact absurd (Or.inr h1) h2
        · exact h1
      · intro hx; refine ⟨Or.inr hx, ?_⟩; rintro (rfl | rfl) <;> contradiction
    have sd2 : ∀ Z ∈ Lk, insert a (insert b Z) \ {a, b} = Z := by
      intro Z hZ; obtain ⟨ha, hb⟩ := hLsub Z hZ
      ext x; simp only [mem_sdiff, mem_insert, mem_singleton]
      constructor
      · rintro ⟨h1 | h1 | h1, h2⟩
        · exact absurd (Or.inl h1) h2
        · exact absurd (Or.inr h1) h2
        · exact h1
      · intro hx; refine ⟨Or.inr (Or.inr hx), ?_⟩; rintro (rfl | rfl) <;> contradiction
    have hk' : ∀ Z ∈ Lk, ¬ (Z.card < k) := fun Z hZ => by rw [hLcard Z hZ]; omega
    -- slice ∅
    have recA : ∀ (A B C : Finset (Finset α)), A ⊆ Lk → ∀ Z ∈ Lk,
        (Z ∈ slFam a b k A B C ↔ Z ∈ A) := by
      intro A B C hA Z hZ
      obtain ⟨ha, hb⟩ := hLsub Z hZ
      rw [mem]
      constructor
      · rintro (h1 | ⟨-, -, h1⟩ | ⟨-, h1, -⟩ | ⟨h1, -, -⟩)
        · exact absurd h1 (by have := neU Z hZ ∅ (notMem_empty b); rwa [empty_union] at this)
        · rw [hLsd Z hZ] at h1; exact h1.resolve_left (hk' Z hZ)
        · exact absurd h1 hb
        · exact absurd h1 ha
      · intro h1; exact Or.inr (Or.inl ⟨ha, hb, Or.inr (by rw [hLsd Z hZ]; exact h1)⟩)
    have recB : ∀ (A B C : Finset (Finset α)), B ⊆ Lk → ∀ Z ∈ Lk,
        (insert b Z ∈ slFam a b k A B C ↔ Z ∈ B) := by
      intro A B C hB Z hZ
      obtain ⟨ha, hb⟩ := hLsub Z hZ
      have haZ : a ∉ insert b Z := by
        rw [mem_insert, not_or]; exact ⟨hab, ha⟩
      rw [mem]
      constructor
      · rintro (h1 | ⟨-, h1, -⟩ | ⟨-, -, h1⟩ | ⟨h1, -, -⟩)
        · exact absurd (by rw [h1]; exact mem_univ a) haZ
        · exact absurd (mem_insert_self b Z) h1
        · rw [sd1 Z hZ] at h1; exact h1.resolve_left (hk' Z hZ)
        · exact absurd h1 haZ
      · intro h1
        exact Or.inr (Or.inr (Or.inl ⟨haZ, mem_insert_self b Z, Or.inr (by rw [sd1 Z hZ]; exact h1)⟩))
    have recC : ∀ (A B C : Finset (Finset α)), C ⊆ Lk → ∀ Z ∈ Lk,
        (insert a (insert b Z) ∈ slFam a b k A B C ↔ Z ∈ C) := by
      intro A B C hC Z hZ
      obtain ⟨ha, hb⟩ := hLsub Z hZ
      rw [mem]
      constructor
      · rintro (h1 | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨-, -, h1⟩)
        · -- impossible: `Z` has `k < |O|` elements, so some point of `O` is missing
          exfalso
          have hlt : Z.card < O.card := by rw [hLcard Z hZ, hOc]; exact hkn
          obtain ⟨x, hxO, hxZ⟩ := exists_mem_notMem_of_card_lt_card hlt
          have hx : x ∈ insert a (insert b Z) := by rw [h1]; exact mem_univ x
          simp only [hO, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at hxO
          rcases mem_insert.1 hx with h2 | h2
          · exact hxO.1 h2
          rcases mem_insert.1 h2 with h3 | h3
          · exact hxO.2 h3
          · exact hxZ h3
        · exact absurd (mem_insert_self a _) h1
        · exact absurd (mem_insert_self a _) h1
        · rw [sd2 Z hZ] at h1; exact h1.resolve_left (hk' Z hZ)
      · intro h1
        exact Or.inr (Or.inr (Or.inr ⟨mem_insert_self a _, mem_insert_of_mem (mem_insert_self b Z),
          Or.inr (by rw [sd2 Z hZ]; exact h1)⟩))
    obtain ⟨p1, p2, p3⟩ := p
    obtain ⟨q1, q2, q3⟩ := q
    simp only at hp hq h ⊢
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext Z; constructor <;> intro hZ
      · have hZL := hp.1 hZ
        exact (recA q1 q2 q3 hq.1 Z hZL).1 (h ▸ (recA p1 p2 p3 hp.1 Z hZL).2 hZ)
      · have hZL := hq.1 hZ
        exact (recA p1 p2 p3 hp.1 Z hZL).1 (h.symm ▸ (recA q1 q2 q3 hq.1 Z hZL).2 hZ)
    · ext Z; constructor <;> intro hZ
      · have hZL := hp.2.1 hZ
        exact (recB q1 q2 q3 hq.2.1 Z hZL).1 (h ▸ (recB p1 p2 p3 hp.2.1 Z hZL).2 hZ)
      · have hZL := hq.2.1 hZ
        exact (recB p1 p2 p3 hp.2.1 Z hZL).1 (h.symm ▸ (recB q1 q2 q3 hq.2.1 Z hZL).2 hZ)
    · ext Z; constructor <;> intro hZ
      · have hZL := hp.2.2 hZ
        exact (recC q1 q2 q3 hq.2.2 Z hZL).1 (h ▸ (recC p1 p2 p3 hp.2.2 Z hZL).2 hZ)
      · have hZL := hq.2.2 hZ
        exact (recC p1 p2 p3 hp.2.2 Z hZL).1 (h.symm ▸ (recC q1 q2 q3 hq.2.2 Z hZL).2 hZ)

end propI3


/-! ## Proposition I.4 (level shift)

Plain-language reading. `lsFam a b k A B C` is the family on `α` whose members are `univ` and the sets `X` with
`Y = X \ {a, b}` such that: `Y` has ≤ k elements or lies in `A`, if `X` misses both `a` and `b`; `Y` has < k elements
or lies in `B`, if `X` contains exactly one of `a`, `b`; `Y` has < k elements or lies in `C`, if `X` contains both.
For `A` a family of `(k+1)`-sets, `B, C` families of `k`-sets (all inside `O = univ \ {a, b}`) and `k ≥ 2`, it is a T1
closure system fixed by the transposition `swap a b` and containing `{a, b}`; different `(A, B, C)` give different
families when `k + 1 < |O|`. Main theorem `two_pow_level_shift_le_fixed`:
  `2 ^ (C(|α|-2, k+1) + 2·C(|α|-2, k)) ≤ #{T1 systems F : swap a b • F = F ∧ {a, b} ∈ F}`. -/

section propI4
open Pointwise
variable {α : Type*} [DecidableEq α] [Fintype α]

/-- Membership predicate of the level-shifted, `(a b)`-symmetric family. -/
def lsPred (a b : α) (k : ℕ) (A B C : Finset (Finset α)) (X : Finset α) : Prop :=
  X = univ ∨
  (a ∉ X ∧ b ∉ X ∧ ((X \ {a, b}).card ≤ k ∨ X \ {a, b} ∈ A)) ∨
  (a ∉ X ∧ b ∈ X ∧ ((X \ {a, b}).card < k ∨ X \ {a, b} ∈ B)) ∨
  (a ∈ X ∧ b ∉ X ∧ ((X \ {a, b}).card < k ∨ X \ {a, b} ∈ B)) ∨
  (a ∈ X ∧ b ∈ X ∧ ((X \ {a, b}).card < k ∨ X \ {a, b} ∈ C))

instance (a b : α) (k : ℕ) (A B C : Finset (Finset α)) : DecidablePred (lsPred a b k A B C) := by
  intro X; unfold lsPred; infer_instance

/-- The level-shifted family. -/
def lsFam (a b : α) (k : ℕ) (A B C : Finset (Finset α)) : Finset (Finset α) :=
  univ.filter (lsPred a b k A B C)

lemma lsPred_low {a b : α} {k : ℕ} {A B C : Finset (Finset α)} {Z : Finset α}
    (hc : (Z \ {a, b}).card < k) : lsPred a b k A B C Z := by
  by_cases ha : a ∈ Z <;> by_cases hb : b ∈ Z
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨ha, hb, Or.inl hc⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, hb, Or.inl hc⟩)))
  · exact Or.inr (Or.inr (Or.inl ⟨ha, hb, Or.inl hc⟩))
  · exact Or.inr (Or.inl ⟨ha, hb, Or.inl hc.le⟩)

lemma lsPred_shape {a b : α} {k : ℕ} {A B C : Finset (Finset α)}
    (hA : ∀ Z ∈ A, Z.card = k + 1) (hB : ∀ Z ∈ B, Z.card = k) (hC : ∀ Z ∈ C, Z.card = k)
    {X : Finset α} (h : lsPred a b k A B C X) (hu : X ≠ univ) :
    (X \ {a, b}).card ≤ k + 1 ∧ (a ∈ X ∨ b ∈ X → (X \ {a, b}).card ≤ k) := by
  rcases h with h | ⟨ha, hb, h⟩ | ⟨ha, hb, h⟩ | ⟨ha, hb, h⟩ | ⟨ha, hb, h⟩
  · exact absurd h hu
  · refine ⟨?_, fun h' => by rcases h' with h' | h' <;> contradiction⟩
    rcases h with h | h
    · omega
    · exact (hA _ h).le
  · have : (X \ {a, b}).card ≤ k := by
      rcases h with h | h
      · exact h.le
      · exact (hB _ h).le
    exact ⟨by omega, fun _ => this⟩
  · have : (X \ {a, b}).card ≤ k := by
      rcases h with h | h
      · exact h.le
      · exact (hB _ h).le
    exact ⟨by omega, fun _ => this⟩
  · have : (X \ {a, b}).card ≤ k := by
      rcases h with h | h
      · exact h.le
      · exact (hC _ h).le
    exact ⟨by omega, fun _ => this⟩

omit [Fintype α] in
lemma subset_of_sdiff_pair_eq {a b : α} {U V : Finset α} (hUV : U \ {a, b} = V \ {a, b})
    (ha : a ∈ U → a ∈ V) (hb : b ∈ U → b ∈ V) : U ⊆ V := by
  intro x hx
  by_cases hxa : x = a
  · subst hxa; exact ha hx
  by_cases hxb : x = b
  · subst hxb; exact hb hx
  have : x ∈ U \ {a, b} := by simp [hx, hxa, hxb]
  rw [hUV] at this
  exact (mem_sdiff.1 this).1

lemma lsPred_inter {a b : α} {k : ℕ} {A B C : Finset (Finset α)}
    (hA : ∀ Z ∈ A, Z.card = k + 1) (hB : ∀ Z ∈ B, Z.card = k) (hC : ∀ Z ∈ C, Z.card = k)
    {X Y : Finset α} (hX : lsPred a b k A B C X) (hY : lsPred a b k A B C Y) :
    lsPred a b k A B C (X ∩ Y) := by
  by_cases hXu : X = univ
  · rw [hXu, univ_inter]; exact hY
  by_cases hYu : Y = univ
  · rw [hYu, inter_univ]; exact hX
  obtain ⟨hX1, hX2⟩ := lsPred_shape hA hB hC hX hXu
  obtain ⟨hY1, hY2⟩ := lsPred_shape hA hB hC hY hYu
  by_cases hlow : ((X ∩ Y) \ {a, b}).card < k
  · exact lsPred_low hlow
  rw [inter_sdiff_pair] at hlow
  by_cases htr : (a ∈ X ∧ a ∈ Y) ∨ (b ∈ X ∧ b ∈ Y)
  · -- a common point of the traces: both parts in `O` have ≤ k elements, hence coincide
    have hXk := hX2 (by rcases htr with h | h; exacts [Or.inl h.1, Or.inr h.1])
    have hYk := hY2 (by rcases htr with h | h; exacts [Or.inl h.2, Or.inr h.2])
    have h1 : X \ {a, b} ∩ (Y \ {a, b}) = X \ {a, b} :=
      eq_of_subset_of_card_le inter_subset_left (by omega)
    have h2 : X \ {a, b} ∩ (Y \ {a, b}) = Y \ {a, b} :=
      eq_of_subset_of_card_le inter_subset_right (by omega)
    have hXY : X \ {a, b} = Y \ {a, b} := h1.symm.trans h2
    by_cases hc : (a ∈ X → a ∈ Y) ∧ (b ∈ X → b ∈ Y)
    · rw [inter_eq_left.2 (subset_of_sdiff_pair_eq hXY hc.1 hc.2)]; exact hX
    · have hc' : (a ∈ Y → a ∈ X) ∧ (b ∈ Y → b ∈ X) := by
        by_cases ha1 : a ∈ X <;> by_cases ha2 : a ∈ Y <;> by_cases hb1 : b ∈ X <;>
          by_cases hb2 : b ∈ Y <;> simp_all
      rw [inter_eq_right.2 (subset_of_sdiff_pair_eq hXY.symm hc'.1 hc'.2)]; exact hY
  · have ha : a ∉ X ∩ Y := fun h => htr (Or.inl (mem_inter.1 h))
    have hb : b ∉ X ∩ Y := fun h => htr (Or.inr (mem_inter.1 h))
    by_cases hk : ((X ∩ Y) \ {a, b}).card ≤ k
    · exact Or.inr (Or.inl ⟨ha, hb, Or.inl hk⟩)
    · -- `k + 1` points in common: both are `(k+1)`-sets with trace ∅, hence equal
      rw [inter_sdiff_pair] at hk
      have h1 : X \ {a, b} ∩ (Y \ {a, b}) = X \ {a, b} :=
        eq_of_subset_of_card_le inter_subset_left (by omega)
      have h2 : X \ {a, b} ∩ (Y \ {a, b}) = Y \ {a, b} :=
        eq_of_subset_of_card_le inter_subset_right (by omega)
      have hXY : X \ {a, b} = Y \ {a, b} := h1.symm.trans h2
      have hXa : a ∉ X := fun h => by have := hX2 (Or.inl h); rw [← h1] at this; omega
      have hXb : b ∉ X := fun h => by have := hX2 (Or.inr h); rw [← h1] at this; omega
      rw [inter_eq_left.2 (subset_of_sdiff_pair_eq hXY (fun h => absurd h hXa) (fun h => absurd h hXb))]
      exact hX

lemma mem_swap_smul {a b x : α} {X : Finset α} : x ∈ (Equiv.swap a b) • X ↔ Equiv.swap a b x ∈ X := by
  rw [← Finset.inv_smul_mem_iff, Equiv.swap_inv, Equiv.Perm.smul_def]

lemma lsPred_swap {a b : α} {k : ℕ} {A B C : Finset (Finset α)} (X : Finset α) :
    lsPred a b k A B C ((Equiv.swap a b) • X) ↔ lsPred a b k A B C X := by
  have hA : a ∈ (Equiv.swap a b) • X ↔ b ∈ X := by rw [mem_swap_smul, Equiv.swap_apply_left]
  have hB : b ∈ (Equiv.swap a b) • X ↔ a ∈ X := by rw [mem_swap_smul, Equiv.swap_apply_right]
  have hS : (Equiv.swap a b) • X \ {a, b} = X \ {a, b} := by
    ext x
    simp only [mem_sdiff, mem_insert, mem_singleton, not_or]
    constructor
    · rintro ⟨h, hxa, hxb⟩
      rw [mem_swap_smul, Equiv.swap_apply_of_ne_of_ne hxa hxb] at h; exact ⟨h, hxa, hxb⟩
    · rintro ⟨h, hxa, hxb⟩
      rw [mem_swap_smul, Equiv.swap_apply_of_ne_of_ne hxa hxb]; exact ⟨h, hxa, hxb⟩
  have hU : (Equiv.swap a b) • X = univ ↔ X = univ := by
    simp only [eq_univ_iff_forall, mem_swap_smul]
    constructor
    · intro h x; have := h (Equiv.swap a b x); rwa [Equiv.swap_apply_self] at this
    · intro h x; exact h _
  unfold lsPred
  rw [hA, hB, hS, hU]
  constructor
  · rintro (h | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h2, h1, h3⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1, h3⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨h2, h1, h3⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, h1, h3⟩)))
  · rintro (h | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h2, h1, h3⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1, h3⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨h2, h1, h3⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, h1, h3⟩)))

/-- The level-shifted family is a T1 system, fixed by `swap a b`, containing `{a, b}`. -/
theorem lsFam_mem {a b : α} {k : ℕ} (hk : 2 ≤ k) {A B C : Finset (Finset α)}
    (hA : ∀ Z ∈ A, Z.card = k + 1) (hB : ∀ Z ∈ B, Z.card = k) (hC : ∀ Z ∈ C, Z.card = k) :
    lsFam a b k A B C ∈
      (T1Fam α).filter (fun F => Equiv.swap a b • F = F ∧ ({a, b} : Finset α) ∈ F) := by
  have mem : ∀ X, X ∈ lsFam a b k A B C ↔ lsPred a b k A B C X := fun X => by simp [lsFam]
  simp only [T1Fam, mem_filter, mem_univ, true_and]
  refine ⟨⟨?_, (mem _).2 (Or.inl rfl), (mem _).2 (lsPred_low (by simp; omega)), ?_⟩, ?_,
    (mem _).2 (lsPred_low (by simp; omega))⟩
  · intro X hX Y hY
    exact (mem _).2 (lsPred_inter hA hB hC ((mem _).1 hX) ((mem _).1 hY))
  · intro z
    refine (mem _).2 (lsPred_low ?_)
    calc ({z} \ {a, b} : Finset α).card ≤ ({z} : Finset α).card := card_le_card sdiff_subset
      _ = 1 := card_singleton z
      _ < k := by omega
  · ext X
    rw [← Finset.inv_smul_mem_iff, Equiv.swap_inv, mem, mem, lsPred_swap]

/-- **Proposition I.4** (finite form): at least `2^(C(m,k+1) + 2·C(m,k))` T1 systems (m = |α| − 2) are fixed by the
transposition `(a b)` and contain `{a, b}`. -/
theorem two_pow_level_shift_le_fixed (a b : α) (hab : a ≠ b) (k : ℕ) (hk : 2 ≤ k)
    (hkn : k + 1 < Fintype.card α - 2) :
    2 ^ ((Fintype.card α - 2).choose (k + 1) + 2 * (Fintype.card α - 2).choose k) ≤
      ((T1Fam α).filter (fun F => Equiv.swap a b • F = F ∧ ({a, b} : Finset α) ∈ F)).card := by
  set O : Finset α := univ \ {a, b} with hO
  have hOc : O.card = Fintype.card α - 2 := by
    rw [hO, card_sdiff_of_subset (subset_univ _), card_univ, card_pair hab]
  have hsubO : ∀ Z : Finset α, Z ⊆ O → a ∉ Z ∧ b ∉ Z := by
    intro Z h
    exact ⟨fun h' => by simpa [hO] using h h', fun h' => by simpa [hO] using h h'⟩
  have sd0 : ∀ Z : Finset α, a ∉ Z → b ∉ Z → Z \ {a, b} = Z := by
    intro Z ha hb
    ext x; simp only [mem_sdiff, mem_insert, mem_singleton]
    constructor
    · exact fun h => h.1
    · intro hx; exact ⟨hx, by rintro (rfl | rfl) <;> contradiction⟩
  have sd1 : ∀ Z : Finset α, a ∉ Z → b ∉ Z → insert b Z \ {a, b} = Z := by
    intro Z ha hb
    ext x; simp only [mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact absurd (Or.inr h1) h2
      · exact h1
    · intro hx; refine ⟨Or.inr hx, ?_⟩; rintro (rfl | rfl) <;> contradiction
  have sd2 : ∀ Z : Finset α, a ∉ Z → b ∉ Z → insert a (insert b Z) \ {a, b} = Z := by
    intro Z ha hb
    ext x; simp only [mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h1 | h1 | h1, h2⟩
      · exact absurd (Or.inl h1) h2
      · exact absurd (Or.inr h1) h2
      · exact h1
    · intro hx; refine ⟨Or.inr (Or.inr hx), ?_⟩; rintro (rfl | rfl) <;> contradiction
  set L1 := O.powersetCard (k + 1) with hL1
  set L0 := O.powersetCard k with hL0
  have hL1c : ∀ Z ∈ L1, Z.card = k + 1 := fun Z hZ => (mem_powersetCard.1 hZ).2
  have hL0c : ∀ Z ∈ L0, Z.card = k := fun Z hZ => (mem_powersetCard.1 hZ).2
  have hL1s : ∀ Z ∈ L1, a ∉ Z ∧ b ∉ Z := fun Z hZ => hsubO Z (mem_powersetCard.1 hZ).1
  have hL0s : ∀ Z ∈ L0, a ∉ Z ∧ b ∉ Z := fun Z hZ => hsubO Z (mem_powersetCard.1 hZ).1
  set D := L1.powerset ×ˢ L0.powerset ×ˢ L0.powerset with hD
  have hDcard : D.card = 2 ^ ((Fintype.card α - 2).choose (k + 1) + 2 * (Fintype.card α - 2).choose k) := by
    rw [hD, card_product, card_product, card_powerset, card_powerset, card_powersetCard,
      card_powersetCard, hOc]
    ring
  rw [← hDcard]
  have mem : ∀ (A B C : Finset (Finset α)) X, X ∈ lsFam a b k A B C ↔ lsPred a b k A B C X :=
    fun A B C X => by simp [lsFam]
  refine card_le_card_of_injOn (fun p => lsFam a b k p.1 p.2.1 p.2.2) ?_ ?_
  · intro p hp
    simp only [hD, coe_product, Set.mem_prod, mem_coe, mem_powerset] at hp
    exact lsFam_mem hk (fun Z hZ => hL1c Z (hp.1 hZ)) (fun Z hZ => hL0c Z (hp.2.1 hZ))
      (fun Z hZ => hL0c Z (hp.2.2 hZ))
  · intro p hp q hq h
    simp only [hD, coe_product, Set.mem_prod, mem_coe, mem_powerset] at hp hq
    simp only at h
    -- recovery of the three families
    have recA : ∀ (A B C : Finset (Finset α)), ∀ Z ∈ L1, (Z ∈ lsFam a b k A B C ↔ Z ∈ A) := by
      intro A B C Z hZ
      obtain ⟨ha, hb⟩ := hL1s Z hZ
      rw [mem]
      constructor
      · rintro (h1 | ⟨-, -, h1⟩ | ⟨-, h1, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩)
        · exact absurd (h1 ▸ mem_univ b) hb
        · rw [sd0 Z ha hb] at h1
          exact h1.resolve_left (by rw [hL1c Z hZ]; omega)
        · exact absurd h1 hb
        · exact absurd h1 ha
        · exact absurd h1 ha
      · intro h1; exact Or.inr (Or.inl ⟨ha, hb, Or.inr (by rw [sd0 Z ha hb]; exact h1)⟩)
    have recB : ∀ (A B C : Finset (Finset α)), ∀ Z ∈ L0, (insert b Z ∈ lsFam a b k A B C ↔ Z ∈ B) := by
      intro A B C Z hZ
      obtain ⟨ha, hb⟩ := hL0s Z hZ
      have haZ : a ∉ insert b Z := by
        rw [mem_insert, not_or]; exact ⟨hab, ha⟩
      rw [mem]
      constructor
      · rintro (h1 | ⟨-, h1, -⟩ | ⟨-, -, h1⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩)
        · exact absurd (h1 ▸ mem_univ a) haZ
        · exact absurd (mem_insert_self b Z) h1
        · rw [sd1 Z ha hb] at h1
          exact h1.resolve_left (by rw [hL0c Z hZ]; omega)
        · exact absurd h1 haZ
        · exact absurd h1 haZ
      · intro h1
        exact Or.inr (Or.inr (Or.inl ⟨haZ, mem_insert_self b Z, Or.inr (by rw [sd1 Z ha hb]; exact h1)⟩))
    have recC : ∀ (A B C : Finset (Finset α)), ∀ Z ∈ L0,
        (insert a (insert b Z) ∈ lsFam a b k A B C ↔ Z ∈ C) := by
      intro A B C Z hZ
      obtain ⟨ha, hb⟩ := hL0s Z hZ
      rw [mem]
      constructor
      · rintro (h1 | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨-, h1, -⟩ | ⟨-, -, h1⟩)
        · exfalso
          have hlt : Z.card < O.card := by rw [hL0c Z hZ, hOc]; omega
          obtain ⟨x, hxO, hxZ⟩ := exists_mem_notMem_of_card_lt_card hlt
          have hx : x ∈ insert a (insert b Z) := by rw [h1]; exact mem_univ x
          simp only [hO, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at hxO
          rcases mem_insert.1 hx with h2 | h2
          · exact hxO.1 h2
          rcases mem_insert.1 h2 with h3 | h3
          · exact hxO.2 h3
          · exact hxZ h3
        · exact absurd (mem_insert_self a _) h1
        · exact absurd (mem_insert_self a _) h1
        · exact absurd (mem_insert_of_mem (mem_insert_self b Z)) h1
        · rw [sd2 Z ha hb] at h1
          exact h1.resolve_left (by rw [hL0c Z hZ]; omega)
      · intro h1
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨mem_insert_self a _, mem_insert_of_mem (mem_insert_self b Z),
          Or.inr (by rw [sd2 Z ha hb]; exact h1)⟩)))
    obtain ⟨p1, p2, p3⟩ := p
    obtain ⟨q1, q2, q3⟩ := q
    simp only at hp hq h ⊢
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext Z; constructor <;> intro hZ
      · have hZL := hp.1 hZ
        exact (recA q1 q2 q3 Z hZL).1 (h ▸ (recA p1 p2 p3 Z hZL).2 hZ)
      · have hZL := hq.1 hZ
        exact (recA p1 p2 p3 Z hZL).1 (h.symm ▸ (recA q1 q2 q3 Z hZL).2 hZ)
    · ext Z; constructor <;> intro hZ
      · have hZL := hp.2.1 hZ
        exact (recB q1 q2 q3 Z hZL).1 (h ▸ (recB p1 p2 p3 Z hZL).2 hZ)
      · have hZL := hq.2.1 hZ
        exact (recB p1 p2 p3 Z hZL).1 (h.symm ▸ (recB q1 q2 q3 Z hZL).2 hZ)
    · ext Z; constructor <;> intro hZ
      · have hZL := hp.2.2 hZ
        exact (recC q1 q2 q3 Z hZL).1 (h ▸ (recC p1 p2 p3 Z hZL).2 hZ)
      · have hZL := hq.2.2 hZ
        exact (recC p1 p2 p3 Z hZL).1 (h.symm ▸ (recC q1 q2 q3 Z hZL).2 hZ)

/-- `X_n ≤ N(n-2)^3`: a family in `EFam a b` has the implication `a → b` (a member containing `a` but not `b` would
meet `{a, b}` in `{a}`), so it is determined by three ∩-closed slices on the other `n - 2` points. -/
theorem card_EFam_le (a b : α) (hab : a ≠ b) : (EFam a b).card ≤ N (Fintype.card α - 2) ^ 3 := by
  have hb : b ∉ ({a} : Finset α) := by rw [mem_singleton]; exact hab.symm
  have h := card_dep_set_le {a} b hb
  have h3 : N (Fintype.card α - (({a} : Finset α).card + 1)) ^ (2 ^ (({a} : Finset α).card + 1) - 1)
      = N (Fintype.card α - 2) ^ 3 := by rw [card_singleton]; norm_num
  rw [h3] at h
  refine le_trans (card_le_card ?_) h
  intro F hF
  simp only [EFam, ICFam, mem_filter, mem_univ, true_and] at hF ⊢
  obtain ⟨hi, -, -, -, ha, hab'⟩ := hF
  refine ⟨hi, fun Y hY hsub => ?_⟩
  rw [singleton_subset_iff] at hsub
  by_contra hbY
  apply ha
  have : ({a, b} : Finset α) ∩ Y = {a} := by
    ext x
    simp only [mem_inter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hx⟩
      · rfl
      · exact absurd hx hbY
    · rintro rfl; exact ⟨Or.inl rfl, hsub⟩
  rw [← this]; exact hi _ hab' _ hY

end propI4


/-! ## Lower bound for the asymmetry correction (finite form of the lower half of Theorem B′)

Plain-language reading: `fact_mul_a_ge` says n!·a(n) ≥ L(n) + C(n,2)·2^(C(n−2,k+1) + 2·C(n−2,k)) whenever 2 ≤ k and
k + 1 < n − 2: by Burnside, n!·a(n) − L(n) is the total number of fixed points of the non-identity permutations, and each
of the C(n,2) transpositions fixes at least 2^(…) T1 systems (Proposition I.4). Together with `fact_mul_a_le` this
brackets the correction n!·a(n) − L(n) from both sides. -/

section asymLower
open Pointwise

lemma swap_injOn_lt (n : ℕ) :
    Set.InjOn (fun p : Fin n × Fin n => Equiv.swap p.1 p.2)
      (((univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)) : Set (Fin n × Fin n)) := by
  rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd h
  replace hab : a < b := by simpa using hab
  replace hcd : c < d := by simpa using hcd
  simp only at h
  have ha : Equiv.swap c d a = b := by rw [← h, Equiv.swap_apply_left]
  have hb : Equiv.swap c d b = a := by rw [← h, Equiv.swap_apply_right]
  have hac : a = c ∨ a = d := by
    by_contra hne
    simp only [not_or] at hne
    rw [Equiv.swap_apply_of_ne_of_ne hne.1 hne.2] at ha
    exact (ne_of_lt hab) ha
  have hbd : b = c ∨ b = d := by
    by_contra hne
    simp only [not_or] at hne
    rw [Equiv.swap_apply_of_ne_of_ne hne.1 hne.2] at hb
    exact (ne_of_lt hab) hb.symm
  rcases hac with rfl | rfl <;> rcases hbd with rfl | rfl <;>
    first
    | rfl
    | exact absurd hab (lt_irrefl _)
    | exact absurd (hab.trans hcd) (lt_irrefl _)
    | exact absurd (hcd.trans hab) (lt_irrefl _)
    | exact absurd hcd (lt_irrefl _)

/-- **Lower bound for n!·a(n) − L(n)** (unconditional). -/
theorem fact_mul_a_ge (n k : ℕ) (hk : 2 ≤ k) (hkn : k + 1 < n - 2) :
    L n + n.choose 2 * 2 ^ ((n - 2).choose (k + 1) + 2 * (n - 2).choose k) ≤ n.factorial * a n := by
  set B := 2 ^ ((n - 2).choose (k + 1) + 2 * (n - 2).choose k) with hB
  set f : Equiv.Perm (Fin n) → ℕ := fun σ => ((T1Fam (Fin n)).filter (fun F => σ • F = F)).card with hf
  set P := (univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2) with hP
  set T := P.image (fun p => Equiv.swap p.1 p.2) with hT
  have hTcard : T.card = n.choose 2 := by
    rw [hT, card_image_of_injOn (swap_injOn_lt n), Fintype.card_product_filter_lt, Fintype.card_fin]
  have h1 : (1 : Equiv.Perm (Fin n)) ∉ T := by
    rw [hT, mem_image]
    rintro ⟨p, hp, h⟩
    have hlt := (mem_filter.1 hp).2
    have := congrArg (fun σ : Equiv.Perm (Fin n) => σ p.1) h
    simp only [Equiv.swap_apply_left, Equiv.Perm.coe_one, id_eq] at this
    exact (ne_of_lt hlt) this.symm
  have hfix : ∀ σ ∈ T, B ≤ f σ := by
    intro σ hσ
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hσ
    have hlt := (mem_filter.1 hp).2
    have := two_pow_level_shift_le_fixed p.1 p.2 (ne_of_lt hlt) k hk (by rw [Fintype.card_fin]; exact hkn)
    rw [Fintype.card_fin] at this
    refine le_trans this (card_le_card ?_)
    intro F hF
    simp only [mem_filter] at hF ⊢
    exact ⟨hF.1, hF.2.1⟩
  have hL : f 1 = L n := by simp [hf, L]
  have hsplit : f 1 + ∑ σ ∈ T, f σ ≤ ∑ σ : Equiv.Perm (Fin n), f σ := by
    rw [← sum_insert h1]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have hT' : n.choose 2 * B ≤ ∑ σ ∈ T, f σ := by
    rw [← hTcard, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum hfix
  rw [mul_comm (n.factorial), ← sum_fixed_eq]
  calc L n + n.choose 2 * B = f 1 + n.choose 2 * B := by rw [hL]
    _ ≤ f 1 + ∑ σ ∈ T, f σ := Nat.add_le_add_left hT' _
    _ ≤ _ := hsplit

end asymLower


/-! ## Corollary I.5 (conditional on Alekseev): the decay of ρ_n is not exponential in K

Plain-language reading. `AlekseevStrong` is the usual upper half of Alekseev's theorem: for every ε > 0, eventually
N(m) ≤ 2^((1+ε)·C(m, ⌊m/2⌋)). Under it, `case1_ge_of_alekseev` says: for every δ > 0 there is n₀ such that for every
finite type α with ≥ n₀ points and a ≠ b, the number of T1 systems fixed by (a b) and containing {a, b} is at least
2^(−δK)·|EFam a b|, K = C(|α|−2, ⌊(|α|−2)/2⌋). Since Fix(τ) ≥ that number, ρ_n = Fix(τ)/(2·X_n) ≥ 2^(−δK)/2: log ρ_n = o(K).
The hypothesis is the only non-formalized input (it is stronger than `AlekseevUpper` above). -/

section corI5
open Filter Topology Pointwise

/-- The upper half of Alekseev's theorem: ∀ ε > 0, eventually `N m ≤ 2^((1+ε)·C(m, ⌊m/2⌋))`. -/
def AlekseevStrong : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, (N m : ℝ) ≤ (2 : ℝ) ^ ((1 + ε) * (m.choose (m / 2) : ℝ))

theorem case1_ge_of_alekseev (hA : AlekseevStrong) (δ : ℝ) (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ (α : Type) [DecidableEq α] [Fintype α] (a b : α), a ≠ b → n₀ ≤ Fintype.card α →
      (2 : ℝ) ^ (-(δ * ((Fintype.card α - 2).choose ((Fintype.card α - 2) / 2) : ℝ))) * ((EFam a b).card : ℝ) ≤
        (((T1Fam α).filter (fun F => Equiv.swap a b • F = F ∧ ({a, b} : Finset α) ∈ F)).card : ℝ) := by
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.1 (hA (δ / 6) (by positivity))
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (2 / δ)
  refine ⟨m₀ + 2 * k₀ + 6, fun α _ _ a b hab hn => ?_⟩
  set m := Fintype.card α - 2 with hm
  set k := m / 2 with hk
  set K := m.choose k with hK
  have hk2 : 2 ≤ k := by omega
  have hkm : k + 1 < Fintype.card α - 2 := by omega
  have hfix := two_pow_level_shift_le_fixed a b hab k hk2 hkm
  have hX := card_EFam_le a b hab
  have hN := hm₀ m (by omega)
  have hKnn : (0 : ℝ) ≤ K := by positivity
  have hchoose : (K : ℝ) * k ≤ (m.choose (k + 1) : ℝ) * ((k : ℝ) + 1) := by
    have h := Nat.choose_succ_right_eq m k
    have hk' : k ≤ m - k := by omega
    have : K * k ≤ m.choose (k + 1) * (k + 1) := by rw [h]; exact Nat.mul_le_mul_left _ hk'
    exact_mod_cast this
  have h2 : 2 < δ * ((k : ℝ) + 1) := by
    have hkk : (k₀ : ℝ) ≤ k := by exact_mod_cast (show k₀ ≤ k by omega)
    have h1 : 2 / δ < (k : ℝ) + 1 := by linarith
    have := mul_lt_mul_of_pos_right h1 hδ
    rw [div_mul_cancel₀ _ (ne_of_gt hδ)] at this
    linarith
  have hkey : 3 * (K : ℝ) - δ / 2 * K ≤ (m.choose (k + 1) : ℝ) + 2 * K := by
    have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h3 : ((K : ℝ) - δ / 2 * K) * ((k : ℝ) + 1) ≤ (m.choose (k + 1) : ℝ) * ((k : ℝ) + 1) := by
      nlinarith [mul_nonneg hKnn (le_of_lt (sub_pos.2 h2)), hchoose]
    have h4 := le_of_mul_le_mul_right h3 hpos
    linarith
  calc (2 : ℝ) ^ (-(δ * (K : ℝ))) * ((EFam a b).card : ℝ)
      ≤ (2 : ℝ) ^ (-(δ * (K : ℝ))) * (N m : ℝ) ^ 3 := by
        gcongr; exact_mod_cast hX
    _ ≤ (2 : ℝ) ^ (-(δ * (K : ℝ))) * ((2 : ℝ) ^ ((1 + δ / 6) * (K : ℝ))) ^ 3 := by gcongr
    _ = (2 : ℝ) ^ (3 * (K : ℝ) - δ / 2 * K) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ ((1 + δ / 6) * (K : ℝ))) 3, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_add (by norm_num)]
        congr 1; push_cast; ring
    _ ≤ (2 : ℝ) ^ (((m.choose (k + 1) + 2 * K : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
    _ = ((2 ^ (m.choose (k + 1) + 2 * K) : ℕ) : ℝ) := by rw [Real.rpow_natCast]; norm_cast
    _ ≤ _ := by exact_mod_cast hfix

end corI5


end Davis
