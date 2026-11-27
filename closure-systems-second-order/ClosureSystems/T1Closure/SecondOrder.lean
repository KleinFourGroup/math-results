import ClosureSystems.T1Closure.ImplicationsA

/-! # T1 closure systems, part: SecondOrder

Alekseev from Balogh–Wagner, Proposition S, Theorems B′ and C, lifting.

Split from the single file Research/T1Closure.lean on 2026-11-14 (scripts/split_t1closure.py); the parts form a linear import chain, and Research/T1Closure.lean keeps the theorem index. -/

open Finset

namespace Davis

/-! ## The upper half of Alekseev's theorem from the count of union-free families (Balogh–Wagner)

Plain-language reading:
* `UnionFree G` : no three pairwise distinct members `A, B, C` of `G` with `A ∪ B = C` (Kleitman's notion, as in
  Balogh–Wagner, "On the number of union-free families", arXiv:1601.03659).
* `UF n` : the number of union-free families of subsets of `Fin n` (Balogh–Wagner's α(n); the empty family and
  families containing `∅` count).
* `not_meetIrr_of_inter` : if `A, B ∈ F`, `A ∩ B = C` and `C ≠ A`, `C ≠ B`, then `C` is not meet-irreducible in `F`.
* `M_le_UF` : `M n ≤ UF n`. A Moore family is determined by its meet-irreducible members (`miInf_eq`); these contain
  no three distinct `A, B, C` with `A ∩ B = C`, so their complements form a union-free family.
* `N_le_two_mul_M` : `N n ≤ 2 · M n`.
* `BaloghWagnerUpper` : for every ε > 0, eventually `UF m ≤ 2^((1+ε)·C(m, ⌊m/2⌋))`, the upper half of Balogh–Wagner's
  Theorem 1.3 (α(n) = 2^{C(n,n/2)(1+o(1))}). It is the only non-formalized input of this section.
* `alekseevStrong_of_BW`, `alekseevUpper_of_strong` : it implies both forms of Alekseev's upper bound used above;
  hence `asymptotic_of_BW` (Theorem B) and `case1_ge_of_BW` (Corollary I.5) hold conditional on Balogh–Wagner.
* `a_le_L` : `a n ≤ L n` (at most one orbit per system).
* `theoremA_of_alekseev`, `theoremA_of_BW` : `log₂ a(n) / C(n, ⌊n/2⌋) → 1` (Theorem A).
-/

section unionfree
open Filter Topology
variable {α : Type*} [DecidableEq α] [Fintype α]

/-- Union-free: no three pairwise distinct members `A, B, C` with `A ∪ B = C`. -/
def UnionFree (G : Finset (Finset α)) : Prop :=
  ∀ A ∈ G, ∀ B ∈ G, ∀ C ∈ G, A ≠ B → A ≠ C → B ≠ C → A ∪ B ≠ C

instance (G : Finset (Finset α)) : Decidable (UnionFree G) := by unfold UnionFree; infer_instance

variable (α) in
def UFFam : Finset (Finset (Finset α)) := univ.filter UnionFree

/-- Balogh–Wagner's α(n): the number of union-free families of subsets of an n-set. -/
def UF (n : ℕ) : ℕ := (UFFam (Fin n)).card

lemma not_meetIrr_of_inter {F : Finset (Finset α)} {A B C : Finset α} (hA : A ∈ F) (hB : B ∈ F)
    (hAC : A ≠ C) (hBC : B ≠ C) (h : A ∩ B = C) : ¬ IsMeetIrr F C := by
  rintro ⟨-, -, hne⟩
  apply hne
  apply Subset.antisymm
  · have hCA : C ⊂ A := Finset.ssubset_iff_subset_ne.2 ⟨by rw [← h]; exact inter_subset_left, hAC.symm⟩
    have hCB : C ⊂ B := Finset.ssubset_iff_subset_ne.2 ⟨by rw [← h]; exact inter_subset_right, hBC.symm⟩
    have h1 : (F.filter (fun Z => C ⊂ Z)).inf id ⊆ A :=
      Finset.inf_le (f := id) (mem_filter.2 ⟨hA, hCA⟩)
    have h2 : (F.filter (fun Z => C ⊂ Z)).inf id ⊆ B :=
      Finset.inf_le (f := id) (mem_filter.2 ⟨hB, hCB⟩)
    have h3 := subset_inter h1 h2
    rwa [h] at h3
  · exact Finset.le_inf (fun Z hZ => (mem_filter.1 hZ).2.subset)

lemma subset_of_meetIrr_subset {F G : Finset (Finset α)} (hG : InterClosed G)
    (hGu : (univ : Finset α) ∈ G) (h : ∀ M, IsMeetIrr F M → M ∈ G) : F ⊆ G := by
  intro Y hY
  rw [← miInf_eq Y hY]
  apply inf_mem_of_interClosed hG hGu
  intro M hM
  exact h M (mem_filter.1 hM).2.1

/-- The complements of the meet-irreducible members of `F`. -/
def miCompl (F : Finset (Finset α)) : Finset (Finset α) := (F.filter (IsMeetIrr F)).image compl

lemma unionFree_miCompl (F : Finset (Finset α)) : UnionFree (miCompl F) := by
  intro A' hA' B' hB' C' hC' hAB hAC hBC hU
  simp only [miCompl, mem_image, mem_filter] at hA' hB' hC'
  obtain ⟨A, ⟨hAF, -⟩, rfl⟩ := hA'
  obtain ⟨B, ⟨hBF, -⟩, rfl⟩ := hB'
  obtain ⟨C, ⟨-, hCmi⟩, rfl⟩ := hC'
  have hI : A ∩ B = C := by
    apply compl_injective
    rw [compl_inter]; exact hU
  exact not_meetIrr_of_inter hAF hBF (fun h => hAC (by rw [h])) (fun h => hBC (by rw [h])) hI hCmi

/-- **Moore families inject into union-free families**: `M n ≤ UF n`. -/
theorem M_le_UF (n : ℕ) : M n ≤ UF n := by
  unfold M UF
  refine card_le_card_of_injOn miCompl ?_ ?_
  · intro F _
    simp only [mem_coe, UFFam, mem_filter, mem_univ, true_and]
    exact unionFree_miCompl F
  · intro F hF G hG h
    have hF' : InterClosed F ∧ (univ : Finset (Fin n)) ∈ F := by simpa [MooreFam] using hF
    have hG' : InterClosed G ∧ (univ : Finset (Fin n)) ∈ G := by simpa [MooreFam] using hG
    have h' : F.filter (IsMeetIrr F) = G.filter (IsMeetIrr G) :=
      Finset.image_injective compl_injective h
    refine Subset.antisymm (subset_of_meetIrr_subset hG'.1 hG'.2 fun M hM => ?_)
      (subset_of_meetIrr_subset hF'.1 hF'.2 fun M hM => ?_)
    · have : M ∈ F.filter (IsMeetIrr F) := mem_filter.2 ⟨hM.1, hM⟩
      rw [h'] at this; exact (mem_filter.1 this).1
    · have : M ∈ G.filter (IsMeetIrr G) := mem_filter.2 ⟨hM.1, hM⟩
      rw [← h'] at this; exact (mem_filter.1 this).1

/-- `N n ≤ 2 · M n`: an ∩-closed family either contains `univ` (a Moore family) or becomes one when `univ` is
added, injectively. -/
theorem N_le_two_mul_M (n : ℕ) : N n ≤ 2 * M n := by
  unfold N M
  rw [← card_filter_add_card_filter_not (s := ICFam (Fin n)) (fun F => (univ : Finset (Fin n)) ∈ F)]
  have h1 : ((ICFam (Fin n)).filter (fun F => (univ : Finset (Fin n)) ∈ F)).card ≤
      (MooreFam (Fin n)).card := by
    apply card_le_card
    intro F hF
    simp only [ICFam, MooreFam, mem_filter, mem_univ, true_and] at hF ⊢
    exact hF
  have h2 : ((ICFam (Fin n)).filter (fun F => ¬ (univ : Finset (Fin n)) ∈ F)).card ≤
      (MooreFam (Fin n)).card := by
    refine card_le_card_of_injOn (insert univ) ?_ ?_
    · intro F hF
      have hF' : InterClosed F ∧ (univ : Finset (Fin n)) ∉ F := by
        simpa [ICFam] using hF
      simp only [mem_coe, MooreFam, mem_filter, mem_univ, true_and]
      refine ⟨?_, mem_insert_self _ _⟩
      intro X hX Y hY
      rw [mem_insert] at hX hY ⊢
      rcases hX with rfl | hX <;> rcases hY with rfl | hY
      · left; exact inter_self _
      · right; rwa [univ_inter]
      · right; rwa [inter_univ]
      · right; exact hF'.1 X hX Y hY
    · intro F hF G hG h
      have hF' : (univ : Finset (Fin n)) ∉ F := by
        have := mem_coe.1 hF; simp only [ICFam, mem_filter] at this; exact this.2
      have hG' : (univ : Finset (Fin n)) ∉ G := by
        have := mem_coe.1 hG; simp only [ICFam, mem_filter] at this; exact this.2
      have h' : insert univ F = insert univ G := h
      rw [← erase_insert hF', ← erase_insert hG', h']
  omega

/-- The upper half of Balogh–Wagner's Theorem 1.3: ∀ ε > 0, eventually `UF m ≤ 2^((1+ε)·C(m, ⌊m/2⌋))`. -/
def BaloghWagnerUpper : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, (UF m : ℝ) ≤ (2 : ℝ) ^ ((1 + ε) * (m.choose (m / 2) : ℝ))

lemma le_choose_mid (m : ℕ) (hm : 2 ≤ m) : m ≤ m.choose (m / 2) := by
  have := Nat.choose_le_middle 1 m
  rwa [Nat.choose_one_right] at this

theorem alekseevStrong_of_BW (h : BaloghWagnerUpper) : AlekseevStrong := by
  intro ε hε
  obtain ⟨j, hj⟩ := exists_nat_gt (2 / ε)
  filter_upwards [h (ε / 2) (by positivity), eventually_ge_atTop (j + 2)] with m hm hmj
  set c : ℝ := (m.choose (m / 2) : ℝ) with hc
  have hcj : (2 / ε) ≤ c := by
    have h1 : (j : ℝ) + 2 ≤ m := by exact_mod_cast hmj
    have h2 : (m : ℝ) ≤ c := by rw [hc]; exact_mod_cast le_choose_mid m (by omega)
    linarith
  have hexp : 1 + (1 + ε / 2) * c ≤ (1 + ε) * c := by
    have : 2 ≤ ε * c := by
      have := mul_le_mul_of_nonneg_left hcj hε.le
      rwa [mul_div_cancel₀ _ hε.ne'] at this
    nlinarith
  have hN : (N m : ℝ) ≤ 2 * (M m : ℝ) := by exact_mod_cast N_le_two_mul_M m
  have hM : (M m : ℝ) ≤ (UF m : ℝ) := by exact_mod_cast M_le_UF m
  calc (N m : ℝ) ≤ 2 * (2 : ℝ) ^ ((1 + ε / 2) * c) := by nlinarith
    _ = (2 : ℝ) ^ (1 + (1 + ε / 2) * c) := by rw [Real.rpow_add two_pos, Real.rpow_one]
    _ ≤ (2 : ℝ) ^ ((1 + ε) * c) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp

theorem alekseevUpper_of_strong (h : AlekseevStrong) : AlekseevUpper := by
  intro k hk
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  filter_upwards [h (1 / k) (by positivity)] with m hm
  have h0 : (0 : ℝ) ≤ N m := Nat.cast_nonneg _
  have key : ((N m ^ k : ℕ) : ℝ) ≤ ((2 ^ ((k + 1) * m.choose (m / 2)) : ℕ) : ℝ) := by
    push_cast
    calc (N m : ℝ) ^ k ≤ ((2 : ℝ) ^ ((1 + 1 / (k : ℝ)) * (m.choose (m / 2) : ℝ))) ^ k :=
          pow_le_pow_left₀ h0 hm k
      _ = (2 : ℝ) ^ ((1 + 1 / (k : ℝ)) * (m.choose (m / 2) : ℝ) * k) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      _ = (2 : ℝ) ^ ((((k + 1) * m.choose (m / 2) : ℕ) : ℝ)) := by
          congr 1; push_cast; field_simp
      _ = (2 : ℝ) ^ ((k + 1) * m.choose (m / 2)) := by
          rw [Real.rpow_natCast]
  exact_mod_cast key

/-- **Theorem B, conditional on Balogh–Wagner** (instead of Alekseev): `L/M → 1` and `n!·a/M → 1`. -/
theorem asymptotic_of_BW (h : BaloghWagnerUpper) :
    Tendsto (fun n => (L n : ℝ) / M n) atTop (𝓝 1) ∧
      Tendsto (fun n => ((n.factorial * a n : ℕ) : ℝ) / M n) atTop (𝓝 1) :=
  asymptotic_of_alekseev (alekseevUpper_of_strong (alekseevStrong_of_BW h))

open Pointwise in
/-- **Corollary I.5, conditional on Balogh–Wagner.** -/
theorem case1_ge_of_BW (h : BaloghWagnerUpper) (δ : ℝ) (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ (α : Type) [DecidableEq α] [Fintype α] (a b : α), a ≠ b → n₀ ≤ Fintype.card α →
      (2 : ℝ) ^ (-(δ * ((Fintype.card α - 2).choose ((Fintype.card α - 2) / 2) : ℝ))) * ((EFam a b).card : ℝ) ≤
        (((T1Fam α).filter (fun F => Equiv.swap a b • F = F ∧ ({a, b} : Finset α) ∈ F)).card : ℝ) :=
  case1_ge_of_alekseev (alekseevStrong_of_BW h) δ hδ

/-- At most one orbit per T1 system: `a n ≤ L n`. -/
lemma a_le_L (n : ℕ) : a n ≤ L n := by
  have h1 : Nat.card (t1Sub (Fin n)) = L n := by
    rw [L, ← Nat.card_eq_finsetCard]
    refine Nat.card_congr (Equiv.subtypeEquivRight ?_)
    intro F
    simp only [T1Fam, mem_filter, mem_univ, true_and]
    exact Iff.rfl
  rw [← h1]
  exact Nat.card_le_card_of_surjective _ Quotient.mk''_surjective

/-- **Theorem A, conditional on Alekseev's upper bound**: `log₂ a(n) / C(n, ⌊n/2⌋) → 1`. -/
theorem theoremA_of_alekseev (hA : AlekseevStrong) :
    Tendsto (fun n : ℕ => Real.logb 2 (a n) / (n.choose (n / 2) : ℝ)) atTop (𝓝 1) := by
  -- lower bound: 2^C ≤ L n ≤ n!·a n ≤ 2^(n·n)·a n, so C − n² ≤ log₂ a(n)
  have hlow : ∀ n : ℕ, 4 ≤ n → (n.choose (n / 2) : ℝ) - (n : ℝ) ^ 2 ≤ Real.logb 2 (a n) := by
    intro n hn
    have hL := two_pow_choose_le_L n (n / 2) (by omega) (by omega)
    have hLa := L_le_fact_mul_a n
    have hf : n.factorial ≤ 2 ^ (n * n) := by
      calc n.factorial ≤ n ^ n := Nat.factorial_le_pow n
        _ ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
        _ = 2 ^ (n * n) := by rw [← pow_mul]
    have hnat : 2 ^ (n.choose (n / 2)) ≤ 2 ^ (n * n) * a n :=
      hL.trans (hLa.trans (Nat.mul_le_mul_right _ hf))
    have hapos : 0 < a n := by
      rcases Nat.eq_zero_or_pos (a n) with h0 | h0
      · rw [h0, mul_zero] at hnat; exact absurd hnat (Nat.not_le.2 (by positivity))
      · exact h0
    have hreal : (2 : ℝ) ^ (n.choose (n / 2)) ≤ (2 : ℝ) ^ (n * n) * (a n : ℝ) := by exact_mod_cast hnat
    have ha0 : (0 : ℝ) < a n := by exact_mod_cast hapos
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hreal
    rw [Real.logb_mul (by positivity) ha0.ne', Real.logb_pow, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)] at this
    push_cast at this
    nlinarith
  -- upper bound: a n ≤ L n ≤ M n ≤ N n ≤ 2^((1+ε)C)
  have hup : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      Real.logb 2 (a n) ≤ (1 + ε) * (n.choose (n / 2) : ℝ) := by
    intro ε hε
    filter_upwards [hA ε hε, eventually_ge_atTop 4] with n hn hn4
    have hL := two_pow_choose_le_L n (n / 2) (by omega) (by omega)
    have hLa := L_le_fact_mul_a n
    have hapos : 0 < a n := by
      rcases Nat.eq_zero_or_pos (a n) with h0 | h0
      · rw [h0, mul_zero] at hLa; have := hL.trans hLa; exact absurd this (Nat.not_le.2 (by positivity))
      · exact h0
    have haN : (a n : ℝ) ≤ N n := by
      have h1 := a_le_L n
      have h2 := L_le_M n
      have h3 : M n ≤ N n := by
        unfold M N; apply card_le_card; intro F hF
        simp only [MooreFam, ICFam, mem_filter, mem_univ, true_and] at hF ⊢; exact hF.1
      exact_mod_cast h1.trans (h2.trans h3)
    have ha0 : (0 : ℝ) < a n := by exact_mod_cast hapos
    calc Real.logb 2 (a n) ≤ Real.logb 2 ((2 : ℝ) ^ ((1 + ε) * (n.choose (n / 2) : ℝ))) :=
          Real.logb_le_logb_of_le (by norm_num) ha0 (haN.trans hn)
      _ = (1 + ε) * (n.choose (n / 2) : ℝ) := Real.logb_rpow (by norm_num) (by norm_num)
  -- n² = o(C(n, ⌊n/2⌋)), from 2^n ≤ (n+1)·C and n³/2^n → 0
  have hsmall : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ 2 ≤ δ * (n.choose (n / 2) : ℝ) := by
    intro δ hδ
    have ht := tendsto_pow_const_div_const_pow_of_one_lt 3 (by norm_num : (1 : ℝ) < 2)
    filter_upwards [(tendsto_order.1 ht).2 (δ / 2) (by positivity), eventually_ge_atTop 1] with n hn hn1
    have h2n : (2 : ℝ) ^ n ≤ (n + 1) * (n.choose (n / 2) : ℝ) := by
      exact_mod_cast two_pow_le_succ_mul_choose n
    have hpos : (0 : ℝ) < 2 ^ n := by positivity
    have h3 : (n : ℝ) ^ 3 < δ / 2 * 2 ^ n := by rwa [div_lt_iff₀ hpos] at hn
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hc0 : (0 : ℝ) ≤ n.choose (n / 2) := Nat.cast_nonneg _
    -- n²·(n+1) ≤ 2n³ < δ·2^n ≤ δ (n+1) C
    have key : (n : ℝ) ^ 2 * (n + 1) ≤ δ * (n.choose (n / 2) : ℝ) * (n + 1) := by nlinarith
    exact le_of_mul_le_mul_right key (by linarith)
  have hC : ∀ᶠ n : ℕ in atTop, (0 : ℝ) < n.choose (n / 2) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact_mod_cast Nat.choose_pos (Nat.div_le_self n 2)
  rw [tendsto_order]
  constructor
  · intro x hx
    filter_upwards [hsmall ((1 - x) / 2) (by linarith), hC, eventually_ge_atTop 4] with n h1 h2 h3
    rw [lt_div_iff₀ h2]
    have := hlow n h3
    nlinarith
  · intro x hx
    filter_upwards [hup ((x - 1) / 2) (by linarith), hC] with n h1 h2
    rw [div_lt_iff₀ h2]
    nlinarith

/-- **Theorem A, conditional on Balogh–Wagner.** -/
theorem theoremA_of_BW (h : BaloghWagnerUpper) :
    Tendsto (fun n : ℕ => Real.logb 2 (a n) / (n.choose (n / 2) : ℝ)) atTop (𝓝 1) :=
  theoremA_of_alekseev (alekseevStrong_of_BW h)

end unionfree


/-! ## Proposition S: a second-order lower bound, L(n) ≥ 2^(C(n,k) + ⌊C(n,k+1)/n⌋)

Plain-language reading:
* `isT1_lowFam'` : `{X : |X| < k} ∪ G ∪ {univ}` is a T1 closure system whenever `k ≥ 2` and any two members of `G`
  meet in a set of size `< k` or in a member of `G`.
* `IsPacking k P` : every member of `P` has `k + 1` elements, and two distinct members share fewer than `k` elements.
* `two_pow_choose_add_card_le_L` : for `2 ≤ k`, `k + 1 < n` and a packing `P` of `(k+1)`-subsets of `Fin n`,
  `2^(C(n,k) + |P|) ≤ L n`. (Family: all sets of size `< k`, any family `A` of `k`-sets, any subfamily `B ⊆ P`, and
  `univ`; `A` and `B` are recovered as the members of sizes `k` and `k + 1`.)
* `sumMod_isPacking` : the `(k+1)`-subsets of `Fin n` whose element sum is `≡ r (mod n)` form a packing
  (the classical sum-mod-n code construction): two of them sharing `k` elements differ by exchanging one element `x` for `y ≠ x`, and
  `x ≢ y (mod n)`.
* `two_pow_choose_add_le_L` : for `2 ≤ k` and `k + 1 < n`: `2^(C(n,k) + ⌊C(n,k+1)/n⌋) ≤ L n` (pigeonhole over `r`).
-/

section secondorder
variable {α : Type*} [DecidableEq α] [Fintype α]

lemma isT1_lowFam' {k : ℕ} (hk2 : 2 ≤ k) {G : Finset (Finset α)}
    (hG : ∀ X ∈ G, ∀ Y ∈ G, (X ∩ Y).card < k ∨ X ∩ Y ∈ G) : IsT1 (lowFam k G) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X hX Y hY
    rw [mem_lowFam] at hX hY ⊢
    rcases hX with hX | hX | rfl
    · exact Or.inl ((card_le_card inter_subset_left).trans_lt hX)
    · rcases hY with hY | hY | rfl
      · exact Or.inl ((card_le_card inter_subset_right).trans_lt hY)
      · rcases hG X hX Y hY with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · rw [inter_univ]; exact Or.inr (Or.inl hX)
    · rw [univ_inter]; exact hY
  · rw [mem_lowFam]; exact Or.inr (Or.inr rfl)
  · rw [mem_lowFam]; left; simp; omega
  · intro i; rw [mem_lowFam]; left; simp; omega

/-- A packing of `(k+1)`-sets: distinct members share fewer than `k` elements. -/
def IsPacking (k : ℕ) (P : Finset (Finset α)) : Prop :=
  (∀ T ∈ P, T.card = k + 1) ∧ ∀ T ∈ P, ∀ T' ∈ P, T ≠ T' → (T ∩ T').card < k

/-- **Proposition S (general form).** -/
theorem two_pow_choose_add_card_le_L (n k : ℕ) (hk2 : 2 ≤ k) (hkn : k + 1 < n)
    (P : Finset (Finset (Fin n))) (hP : IsPacking k P) : 2 ^ (n.choose k + P.card) ≤ L n := by
  set Lk := powersetCard k (univ : Finset (Fin n)) with hLk
  have hc : (Lk.powerset ×ˢ P.powerset).card = 2 ^ (n.choose k + P.card) := by
    rw [card_product, card_powerset, card_powerset, hLk, card_powersetCard, card_univ, Fintype.card_fin,
      pow_add]
  rw [← hc, L]
  have keyA : ∀ A ∈ Lk.powerset, ∀ X ∈ A, X.card = k :=
    fun A hA X hX => (mem_powersetCard.1 (mem_powerset.1 hA hX)).2
  have keyB : ∀ B ∈ P.powerset, ∀ X ∈ B, X.card = k + 1 :=
    fun B hB X hX => hP.1 X (mem_powerset.1 hB hX)
  have hG : ∀ A ∈ Lk.powerset, ∀ B ∈ P.powerset, ∀ X ∈ A ∪ B, ∀ Y ∈ A ∪ B,
      (X ∩ Y).card < k ∨ X ∩ Y ∈ A ∪ B := by
    intro A hA B hB X hX Y hY
    by_cases hXY : X = Y
    · subst hXY; rw [inter_self]; exact Or.inr hX
    rcases mem_union.1 hX with hXA | hXB <;> rcases mem_union.1 hY with hYA | hYB
    · left
      have hXk := keyA A hA X hXA
      have hYk := keyA A hA Y hYA
      rw [← hXk]
      refine card_lt_card (ssubset_of_subset_of_ne inter_subset_left ?_)
      intro h
      exact hXY (eq_of_subset_of_card_le (inter_eq_left.1 h) (by rw [hXk, hYk]))
    · have hXk := keyA A hA X hXA
      by_cases h : X ⊆ Y
      · right; rw [inter_eq_left.2 h]; exact hX
      · left; rw [← hXk]
        refine card_lt_card (ssubset_of_subset_of_ne inter_subset_left ?_)
        intro h'; exact h (inter_eq_left.1 h')
    · have hYk := keyA A hA Y hYA
      by_cases h : Y ⊆ X
      · right; rw [inter_eq_right.2 h]; exact hY
      · left; rw [← hYk]
        refine card_lt_card (ssubset_of_subset_of_ne inter_subset_right ?_)
        intro h'; exact h (inter_eq_right.1 h')
    · left; exact hP.2 X (mem_powerset.1 hB hXB) Y (mem_powerset.1 hB hYB) hXY
  have recA : ∀ A ∈ Lk.powerset, ∀ B ∈ P.powerset,
      (lowFam k (A ∪ B)).filter (fun X => X.card = k) = A := by
    intro A hA B hB; ext X
    rw [mem_filter, mem_lowFam, mem_union]
    constructor
    · rintro ⟨hX | (hX | hX) | rfl, hc⟩
      · omega
      · exact hX
      · have := keyB B hB X hX; omega
      · rw [card_univ, Fintype.card_fin] at hc; omega
    · intro hX; exact ⟨Or.inr (Or.inl (Or.inl hX)), keyA A hA X hX⟩
  have recB : ∀ A ∈ Lk.powerset, ∀ B ∈ P.powerset,
      (lowFam k (A ∪ B)).filter (fun X => X.card = k + 1) = B := by
    intro A hA B hB; ext X
    rw [mem_filter, mem_lowFam, mem_union]
    constructor
    · rintro ⟨hX | (hX | hX) | rfl, hc⟩
      · omega
      · have := keyA A hA X hX; omega
      · exact hX
      · rw [card_univ, Fintype.card_fin] at hc; omega
    · intro hX; exact ⟨Or.inr (Or.inl (Or.inr hX)), keyB B hB X hX⟩
  refine card_le_card_of_injOn (fun p => lowFam k (p.1 ∪ p.2)) ?_ ?_
  · intro p hp
    rw [mem_coe, mem_product] at hp
    simp only [T1Fam, mem_coe, mem_filter, mem_univ, true_and]
    exact isT1_lowFam' hk2 (hG p.1 hp.1 p.2 hp.2)
  · intro p hp q hq h
    rw [mem_coe, mem_product] at hp hq
    have h' : lowFam k (p.1 ∪ p.2) = lowFam k (q.1 ∪ q.2) := h
    refine Prod.ext ?_ ?_
    · rw [← recA p.1 hp.1 p.2 hp.2, ← recA q.1 hq.1 q.2 hq.2, h']
    · rw [← recB p.1 hp.1 p.2 hp.2, ← recB q.1 hq.1 q.2 hq.2, h']

/-- The `(k+1)`-subsets of `Fin n` with element sum `≡ r (mod n)`. -/
def sumMod (n k r : ℕ) : Finset (Finset (Fin n)) :=
  (powersetCard (k + 1) (univ : Finset (Fin n))).filter (fun T => (∑ t ∈ T, (t : ℕ)) % n = r)

lemma sumMod_isPacking (n k r : ℕ) : IsPacking k (sumMod n k r) := by
  refine ⟨fun T hT => (mem_powersetCard.1 (mem_filter.1 hT).1).2, ?_⟩
  intro T hT T' hT' hne
  obtain ⟨hT1, hTr⟩ := mem_filter.1 hT
  obtain ⟨hT1', hTr'⟩ := mem_filter.1 hT'
  have hc : T.card = k + 1 := (mem_powersetCard.1 hT1).2
  have hc' : T'.card = k + 1 := (mem_powersetCard.1 hT1').2
  by_contra hge
  push Not at hge
  have hle : (T ∩ T').card ≤ k := by
    by_contra h
    push Not at h
    have h1 : T ∩ T' = T := eq_of_subset_of_card_le inter_subset_left (by omega)
    have h2 : T ⊆ T' := inter_eq_left.1 h1
    exact hne (eq_of_subset_of_card_le h2 (by omega))
  have hI : (T ∩ T').card = k := le_antisymm hle hge
  have hd : (T \ T').card = 1 := by
    have := card_sdiff_add_card_inter T T'
    omega
  have hd' : (T' \ T).card = 1 := by
    have := card_sdiff_add_card_inter T' T
    rw [inter_comm] at this
    omega
  obtain ⟨x, hx⟩ := card_eq_one.1 hd
  obtain ⟨y, hy⟩ := card_eq_one.1 hd'
  have hsum : ∑ t ∈ T, (t : ℕ) = ∑ t ∈ T ∩ T', (t : ℕ) + x := by
    rw [← sum_sdiff (inter_subset_left : T ∩ T' ⊆ T), sdiff_inter_self_left, hx, sum_singleton,
      add_comm]
  have hsum' : ∑ t ∈ T', (t : ℕ) = ∑ t ∈ T ∩ T', (t : ℕ) + y := by
    rw [← sum_sdiff (inter_subset_right : T ∩ T' ⊆ T'), sdiff_inter_self_right, hy, sum_singleton,
      add_comm]
  have hxy : (x : ℕ) % n = (y : ℕ) % n := by
    rw [hsum] at hTr
    rw [hsum'] at hTr'
    have : (∑ t ∈ T ∩ T', (t : ℕ) + x) % n = (∑ t ∈ T ∩ T', (t : ℕ) + y) % n := by rw [hTr, hTr']
    exact Nat.ModEq.add_left_cancel' _ this
  have hxe : (x : ℕ) = y := by
    rwa [Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] at hxy
  have hx' : x ∈ T \ T' := by rw [hx]; exact mem_singleton_self x
  have hy' : y ∈ T' \ T := by rw [hy]; exact mem_singleton_self y
  have hxy' : x = y := Fin.ext hxe
  subst hxy'
  exact (mem_sdiff.1 hx').2 (mem_sdiff.1 hy').1

/-- **Proposition S.** For `2 ≤ k` and `k + 1 < n`: `2^(C(n,k) + ⌊C(n,k+1)/n⌋) ≤ L n`. -/
theorem two_pow_choose_add_le_L (n k : ℕ) (hk2 : 2 ≤ k) (hkn : k + 1 < n) :
    2 ^ (n.choose k + n.choose (k + 1) / n) ≤ L n := by
  have hn : 0 < n := by omega
  obtain ⟨r, -, hr⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := powersetCard (k + 1) (univ : Finset (Fin n))) (t := range n)
    (f := fun T => (∑ t ∈ T, (t : ℕ)) % n) (fun T _ => mem_range.2 (Nat.mod_lt _ hn))
    (nonempty_range_iff.2 hn.ne') (n := n.choose (k + 1) / n)
    (by rw [card_range, card_powersetCard, card_univ, Fintype.card_fin]; exact Nat.mul_div_le _ _)
  have hr' : n.choose (k + 1) / n ≤ (sumMod n k r).card := hr
  calc 2 ^ (n.choose k + n.choose (k + 1) / n) ≤ 2 ^ (n.choose k + (sumMod n k r).card) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.add_le_add_left hr' _)
    _ ≤ L n := two_pow_choose_add_card_le_L n k hk2 hkn _ (sumMod_isPacking n k r)

end secondorder


/-! ## Corollary S.1: L(n) ≥ 2^(m(n) + ⌊m(n)/(n+2)⌋), m(n) = C(n, ⌊n/2⌋)

Plain-language reading of `two_pow_mid_add_le_L`: for every `n ≥ 4`, the number of T1 closure systems on `n` points is
at least `2^(m + ⌊m/(n+2)⌋)` with `m = C(n, ⌊n/2⌋)`; hence `log₂ L(n) ≥ m(n)·(1 + 1/(n+2)) − 1`. (Proposition S with
`k = ⌊n/2⌋`: for odd `n` the level `k+1` has `m` sets, for even `n` it has `m·k/(k+1)`.) `fact_mul_two_pow_le_a` gives
the same for `n!·a(n)`.
-/

theorem two_pow_mid_add_le_L (n : ℕ) (hn : 4 ≤ n) :
    2 ^ (n.choose (n / 2) + n.choose (n / 2) / (n + 2)) ≤ L n := by
  have hS := two_pow_choose_add_le_L n (n / 2) (by omega) (by omega)
  refine le_trans (Nat.pow_le_pow_right (by norm_num) (Nat.add_le_add_left ?_ _)) hS
  obtain ⟨h, rfl | rfl⟩ := Nat.even_or_odd' n
  · -- n = 2h: C(2h, h+1)·(h+1) = C(2h, h)·h
    have h2 : 2 * h / 2 = h := by omega
    rw [h2]
    have e := Nat.choose_succ_right_eq (2 * h) h
    rw [show 2 * h - h = h by omega] at e
    rw [Nat.le_div_iff_mul_le (by omega)]
    have hx := Nat.div_mul_le_self ((2 * h).choose h) (2 * h + 2)
    -- x·(2h+2) ≤ m  ⇒  x·2h·(h+1) ≤ m·h = C(2h,h+1)·(h+1)
    have key : (2 * h).choose h / (2 * h + 2) * (2 * h) * (h + 1) ≤ (2 * h).choose (h + 1) * (h + 1) := by
      rw [e]
      calc (2 * h).choose h / (2 * h + 2) * (2 * h) * (h + 1)
          = (2 * h).choose h / (2 * h + 2) * (2 * h + 2) * h := by ring
        _ ≤ (2 * h).choose h * h := Nat.mul_le_mul_right _ hx
    exact Nat.le_of_mul_le_mul_right key (by omega)
  · -- n = 2h+1: C(2h+1, h+1) = C(2h+1, h)
    have h2 : (2 * h + 1) / 2 = h := by omega
    rw [h2, Nat.choose_symm_half]
    exact Nat.div_le_div_left (by omega) (by omega)

theorem fact_mul_two_pow_le_a (n : ℕ) (hn : 4 ≤ n) :
    2 ^ (n.choose (n / 2) + n.choose (n / 2) / (n + 2)) ≤ n.factorial * a n :=
  (two_pow_mid_add_le_L n hn).trans (L_le_fact_mul_a n)


/-! ## Theorem B′: the error exponent 1/4 is exact (conditional on Alekseev's upper bound)

Plain-language reading (c(n) = C(n, ⌊n/2⌋)):
* `choose_mid_succ_le` : c(j+1) ≤ 2·c(j) and 2(j+1)·c(j) ≤ (j+2)·c(j+1).
* `choose_mid_succ_ge` : with k = ⌊j/2⌋, k·c(j) ≤ (k+1)·C(j, k+1).
* `card_EFam_le_M_sub_L` : for n ≥ 2, |EFam 0 1| ≤ M n − L n (single-implication families are non-T1 Moore families).
* `thmBprime_M` : assuming `AlekseevStrong`, log₂((M(n) − L(n))/M(n)) / c(n) → −1/4.
* `thmBprime_a` : assuming `AlekseevStrong`, log₂((n!·a(n) − L(n))/L(n)) / c(n) → −1/4.
So both relative errors in Theorem B are 2^{−(1/4+o(1))·c(n)}: the exponent 1/4 is exact (Theorem B′). By
`alekseevStrong_of_BW` the hypothesis can be replaced by `BaloghWagnerUpper` (`thmBprime_M_of_BW`, `thmBprime_a_of_BW`).
-/

section thmBprime
open Filter Topology

lemma choose_mid_succ_le (j : ℕ) : (j + 1).choose ((j + 1) / 2) ≤ 2 * j.choose (j / 2) ∧
    2 * (j + 1) * j.choose (j / 2) ≤ (j + 2) * (j + 1).choose ((j + 1) / 2) := by
  obtain ⟨h, rfl | rfl⟩ := Nat.even_or_odd' j
  · have h1 : (2 * h + 1) / 2 = h := by omega
    have h2 : 2 * h / 2 = h := by omega
    rw [h1, h2]
    have e := Nat.add_one_mul_choose_eq (2 * h) h
    rw [Nat.choose_symm_half] at e
    constructor
    · have : (2 * h + 1).choose h * (h + 1) ≤ 2 * (2 * h).choose h * (h + 1) := by
        rw [← e]; nlinarith [Nat.zero_le ((2 * h).choose h)]
      exact Nat.le_of_mul_le_mul_right this (by omega)
    · have : 2 * (2 * h + 1) * (2 * h).choose h = (2 * h + 2) * (2 * h + 1).choose h := by
        calc 2 * (2 * h + 1) * (2 * h).choose h = 2 * ((2 * h + 1) * (2 * h).choose h) := by ring
          _ = 2 * ((2 * h + 1).choose h * (h + 1)) := by rw [e]
          _ = (2 * h + 2) * (2 * h + 1).choose h := by ring
      exact this.le
  · have h1 : (2 * h + 1 + 1) / 2 = h + 1 := by omega
    have h2 : (2 * h + 1) / 2 = h := by omega
    rw [h1, h2]
    have e := Nat.add_one_mul_choose_eq (2 * h + 1) h
    have hC : (2 * h + 1 + 1).choose (h + 1) = 2 * (2 * h + 1).choose h := by
      apply Nat.eq_of_mul_eq_mul_right (show 0 < h + 1 by omega)
      rw [← e]; ring
    rw [hC]
    exact ⟨le_refl _, by nlinarith [Nat.zero_le ((2 * h + 1).choose h)]⟩

lemma choose_mid_succ_ge (j : ℕ) : (j / 2) * j.choose (j / 2) ≤ (j / 2 + 1) * j.choose (j / 2 + 1) := by
  have e := Nat.choose_succ_right_eq j (j / 2)
  have hk : j / 2 ≤ j - j / 2 := by omega
  calc (j / 2) * j.choose (j / 2) ≤ (j - j / 2) * j.choose (j / 2) := Nat.mul_le_mul_right _ hk
    _ = j.choose (j / 2 + 1) * (j / 2 + 1) := by rw [e]; ring
    _ = (j / 2 + 1) * j.choose (j / 2 + 1) := by ring

lemma M_le_N (n : ℕ) : M n ≤ N n := by
  unfold M N; apply card_le_card; intro F hF
  simp only [MooreFam, ICFam, mem_filter, mem_univ, true_and] at hF ⊢; exact hF.1

lemma card_EFam_le_M_sub_L (n : ℕ) (hn : 2 ≤ n) :
    (EFam (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩).card ≤ M n - L n := by
  have hsub : T1Fam (Fin n) ⊆ MooreFam (Fin n) := by
    intro F hF; simp only [T1Fam, MooreFam, mem_filter, mem_univ, true_and, IsT1] at hF ⊢
    exact ⟨hF.1, hF.2.1⟩
  have h1 : (EFam (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩) ⊆ MooreFam (Fin n) \ T1Fam (Fin n) := by
    intro F hF
    have h := EFam_subset _ _ hF
    simp only [NonT1E, mem_filter, mem_univ, true_and] at h
    rw [Finset.mem_sdiff]
    refine ⟨?_, ?_⟩
    · simp only [MooreFam, mem_filter, mem_univ, true_and]; exact ⟨h.1, h.2.1⟩
    · simp only [T1Fam, mem_filter, mem_univ, true_and]; exact h.2.2.2
  calc _ ≤ (MooreFam (Fin n) \ T1Fam (Fin n)).card := card_le_card h1
    _ = M n - L n := by rw [card_sdiff_of_subset hsub]; rfl

/-- `n² = o(C(n, ⌊n/2⌋))`. -/
lemma sq_le_mul_choose_mid (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ 2 ≤ δ * (n.choose (n / 2) : ℝ) := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 3 (by norm_num : (1 : ℝ) < 2)
  filter_upwards [(tendsto_order.1 ht).2 (δ / 2) (by positivity), eventually_ge_atTop 1] with n hn hn1
  have h2n : (2 : ℝ) ^ n ≤ (n + 1) * (n.choose (n / 2) : ℝ) := by
    exact_mod_cast two_pow_le_succ_mul_choose n
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  have h3 : (n : ℝ) ^ 3 < δ / 2 * 2 ^ n := by rwa [div_lt_iff₀ hpos] at hn
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hc0 : (0 : ℝ) ≤ n.choose (n / 2) := Nat.cast_nonneg _
  have key : (n : ℝ) ^ 2 * (n + 1) ≤ δ * (n.choose (n / 2) : ℝ) * (n + 1) := by nlinarith
  exact le_of_mul_le_mul_right key (by linarith)

/-- Binomial bookkeeping: `4(j+1)(c(j+1) + c(j)) ≤ (3j+9)·c(j+2)`, and `c(j+2) ≤ 4·c(j)`. -/
lemma choose_mid_bookkeeping (j : ℕ) :
    4 * ((j : ℝ) + 1) * (((j + 1).choose ((j + 1) / 2) : ℝ) + (j.choose (j / 2) : ℝ)) ≤
      (3 * (j : ℝ) + 9) * ((j + 2).choose ((j + 2) / 2) : ℝ) ∧
    ((j + 2).choose ((j + 2) / 2) : ℝ) ≤ 4 * (j.choose (j / 2) : ℝ) := by
  obtain ⟨A1, A2⟩ := choose_mid_succ_le j
  obtain ⟨B1, B2⟩ := choose_mid_succ_le (j + 1)
  have A1' : ((j + 1).choose ((j + 1) / 2) : ℝ) ≤ 2 * (j.choose (j / 2) : ℝ) := by exact_mod_cast A1
  have A2' : 2 * ((j : ℝ) + 1) * (j.choose (j / 2) : ℝ) ≤ ((j : ℝ) + 2) * ((j + 1).choose ((j + 1) / 2) : ℝ) := by
    exact_mod_cast A2
  have B1' : ((j + 1 + 1).choose ((j + 1 + 1) / 2) : ℝ) ≤ 2 * ((j + 1).choose ((j + 1) / 2) : ℝ) := by
    exact_mod_cast B1
  have B2' : 2 * ((j : ℝ) + 1 + 1) * ((j + 1).choose ((j + 1) / 2) : ℝ) ≤
      ((j : ℝ) + 1 + 2) * ((j + 1 + 1).choose ((j + 1 + 1) / 2) : ℝ) := by exact_mod_cast B2
  have e : j + 1 + 1 = j + 2 := rfl
  rw [e] at B1' B2'
  have hc1 : (0 : ℝ) ≤ ((j + 1).choose ((j + 1) / 2) : ℝ) := Nat.cast_nonneg _
  constructor
  · linarith
  · linarith

/-- Real-number core of the upper bounds: from `logb D ≤ P + (1+ε)(c1+c2)`, `c ≤ logb Q`, `P ≤ ε c`,
`4(j+1)(c1+c2) ≤ (3j+9) c`, `2 ≤ ε (j+1)`, `0 < ε ≤ min((x+1/4)/4, 1/4)` and `0 < c`, conclude
`logb D − logb Q < x·c`. -/
lemma upper_core {lD lQ P c c1 c2 ε x j : ℝ} (hc : 0 < c) (hj : 0 ≤ j) (hε0 : 0 < ε)
    (hε1 : ε ≤ (x + 1 / 4) / 4) (hε2 : ε ≤ 1 / 4) (u1 : lD ≤ P + (1 + ε) * (c1 + c2)) (u2 : c ≤ lQ)
    (hP : P ≤ ε * c) (hbk : 4 * (j + 1) * (c1 + c2) ≤ (3 * j + 9) * c) (hjε : 2 ≤ ε * (j + 1)) :
    lD - lQ < x * c := by
  have hj1 : (0 : ℝ) < j + 1 := by linarith
  have q : 2 * c ≤ ε * (j + 1) * c := mul_le_mul_of_nonneg_right hjε hc.le
  have q2 : 0 ≤ ε * (j + 1) * c := by positivity
  have hcc : c1 + c2 ≤ (3 / 4 + ε) * c := by
    have : (j + 1) * (4 * (c1 + c2)) ≤ (j + 1) * (3 * c + 4 * ε * c) := by linarith
    have := le_of_mul_le_mul_left this hj1
    linarith
  have s1 : (1 + ε) * (c1 + c2) ≤ (1 + ε) * ((3 / 4 + ε) * c) := mul_le_mul_of_nonneg_left hcc (by linarith)
  have s2 : ε * (ε * c) ≤ (1 / 4) * (ε * c) := mul_le_mul_of_nonneg_right hε2 (by positivity)
  have s3 : ε * c ≤ (x + 1 / 4) / 4 * c := mul_le_mul_of_nonneg_right hε1 hc.le
  have s4 : 0 < (x + 1 / 4) * c := mul_pos (by linarith) hc
  linarith

set_option maxHeartbeats 400000 in
/-- **Theorem B′ for ε₁ = 1 − L/M** (conditional on Alekseev's upper bound). -/
theorem thmBprime_M (hA : AlekseevStrong) :
    Tendsto (fun n : ℕ => Real.logb 2 (((M n - L n : ℕ) : ℝ) / M n) / (n.choose (n / 2) : ℝ))
      atTop (𝓝 (-1 / 4)) := by
  rw [tendsto_order]
  constructor
  · intro x hx
    set ε := (-1 / 4 - x) / 2 with hε
    have hε0 : 0 < ε := by rw [hε]; linarith
    filter_upwards [hA ε hε0, eventually_ge_atTop 6] with n hN hn
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
    have hE := two_pow_three_choose_le_EFam (⟨0, by omega⟩ : Fin (j + 2)) ⟨1, by omega⟩
      (by simp) (j / 2) (by omega) (by rw [Fintype.card_fin]; omega)
    rw [Fintype.card_fin, show j + 2 - 2 = j by omega] at hE
    have hD := hE.trans (card_EFam_le_M_sub_L (j + 2) (by omega))
    have hL := two_pow_choose_le_L (j + 2) ((j + 2) / 2) (by omega) (by omega)
    have hLM := L_le_M (j + 2)
    have hMN := M_le_N (j + 2)
    set c : ℝ := ((j + 2).choose ((j + 2) / 2) : ℝ) with hc
    set c2 : ℝ := (j.choose (j / 2) : ℝ) with hc2
    have hcpos : 0 < c := by rw [hc]; exact_mod_cast Nat.choose_pos (Nat.div_le_self _ 2)
    obtain ⟨-, h4⟩ := choose_mid_bookkeeping j
    have hDr : (2 : ℝ) ^ (3 * j.choose (j / 2)) ≤ ((M (j + 2) - L (j + 2) : ℕ) : ℝ) := by exact_mod_cast hD
    have hDpos : (0 : ℝ) < ((M (j + 2) - L (j + 2) : ℕ) : ℝ) := lt_of_lt_of_le (by positivity) hDr
    have hMr : (M (j + 2) : ℝ) ≤ (2 : ℝ) ^ ((1 + ε) * c) := by
      have : (M (j + 2) : ℝ) ≤ N (j + 2) := by exact_mod_cast hMN
      exact this.trans hN
    have hMpos : (0 : ℝ) < M (j + 2) := by
      have : (2 : ℝ) ^ ((j + 2).choose ((j + 2) / 2)) ≤ M (j + 2) := by exact_mod_cast hL.trans hLM
      exact lt_of_lt_of_le (by positivity) this
    have l1 : 3 * c2 ≤ Real.logb 2 ((M (j + 2) - L (j + 2) : ℕ) : ℝ) := by
      have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hDr
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this
      push_cast at this; rw [hc2]; linarith
    have l2 : Real.logb 2 (M (j + 2) : ℝ) ≤ (1 + ε) * c := by
      have := Real.logb_le_logb_of_le (b := 2) (by norm_num) hMpos hMr
      rwa [Real.logb_rpow (by norm_num) (by norm_num)] at this
    have p2 : ε * c = (-1 / 4 - x) / 2 * c := by rw [hε]
    have p3 : 0 < (-1 / 4 - x) * c := mul_pos (by linarith) hcpos
    rw [lt_div_iff₀ hcpos, Real.logb_div hDpos.ne' hMpos.ne']
    linarith
  · intro x hx
    set ε := min ((x + 1 / 4) / 4) (1 / 4) with hε
    have hε0 : 0 < ε := lt_min (by linarith) (by norm_num)
    have hε1 : ε ≤ (x + 1 / 4) / 4 := min_le_left _ _
    have hε2 : ε ≤ 1 / 4 := min_le_right _ _
    obtain ⟨m0, hm0⟩ := eventually_atTop.1 (hA ε hε0)
    obtain ⟨j0, hj0⟩ := exists_nat_gt (2 / ε)
    filter_upwards [sq_le_mul_choose_mid ε hε0, eventually_ge_atTop (m0 + j0 + 6)] with n hsq hn
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
    have hE := two_pow_three_choose_le_EFam (⟨0, by omega⟩ : Fin (j + 2)) ⟨1, by omega⟩
      (by simp) (j / 2) (by omega) (by rw [Fintype.card_fin]; omega)
    have hD := hE.trans (card_EFam_le_M_sub_L (j + 2) (by omega))
    have hDpos : (0 : ℝ) < ((M (j + 2) - L (j + 2) : ℕ) : ℝ) := by
      have : 0 < M (j + 2) - L (j + 2) := lt_of_lt_of_le (by positivity) hD
      exact_mod_cast this
    have hML := M_le (j + 2) (by omega)
    rw [show j + 2 - 1 = j + 1 by omega, show j + 2 - 2 = j by omega] at hML
    have hL := two_pow_choose_le_L (j + 2) ((j + 2) / 2) (by omega) (by omega)
    have hLM := L_le_M (j + 2)
    set c : ℝ := ((j + 2).choose ((j + 2) / 2) : ℝ) with hc
    set c1 : ℝ := ((j + 1).choose ((j + 1) / 2) : ℝ) with hc1
    set c2 : ℝ := (j.choose (j / 2) : ℝ) with hc2
    have hcpos : 0 < c := by rw [hc]; exact_mod_cast Nat.choose_pos (Nat.div_le_self _ 2)
    obtain ⟨hbk, -⟩ := choose_mid_bookkeeping j
    have hN1 : (N (j + 1) : ℝ) ≤ (2 : ℝ) ^ ((1 + ε) * c1) := hm0 (j + 1) (by omega)
    have hN2 : (N j : ℝ) ≤ (2 : ℝ) ^ ((1 + ε) * c2) := hm0 j (by omega)
    have hj : (2 / ε) < (j : ℝ) + 1 := by
      have : (j0 : ℝ) ≤ j := by exact_mod_cast (show j0 ≤ j by omega)
      linarith
    have hjε : 2 ≤ ε * ((j : ℝ) + 1) := by
      have := (div_lt_iff₀ hε0).1 hj; linarith
    have hDle : ((M (j + 2) - L (j + 2) : ℕ) : ℝ) ≤
        (2 : ℝ) ^ ((2 * ((j : ℝ) + 2)) + (1 + ε) * (c1 + c2)) := by
      have h1 : M (j + 2) - L (j + 2) ≤ (j + 2) * (j + 1) * (N (j + 1) * N j) := by omega
      have h1r : ((M (j + 2) - L (j + 2) : ℕ) : ℝ) ≤ ((j : ℝ) + 2) * ((j : ℝ) + 1) * ((N (j + 1) : ℝ) * N j) := by
        exact_mod_cast h1
      have hpoly : ((j : ℝ) + 2) * ((j : ℝ) + 1) ≤ (2 : ℝ) ^ (2 * ((j : ℝ) + 2)) := by
        have h2 : ((j : ℝ) + 2) ≤ (2 : ℝ) ^ ((j : ℝ) + 2) := by
          have := Nat.lt_two_pow_self (n := j + 2)
          have h' : ((j + 2 : ℕ) : ℝ) ≤ ((2 ^ (j + 2) : ℕ) : ℝ) := by exact_mod_cast this.le
          push_cast at h'
          rw [← Real.rpow_natCast] at h'; push_cast at h'; exact h'
        have h3 : ((j : ℝ) + 1) ≤ ((j : ℝ) + 2) := by linarith
        calc ((j : ℝ) + 2) * ((j : ℝ) + 1) ≤ ((j : ℝ) + 2) * ((j : ℝ) + 2) :=
              mul_le_mul_of_nonneg_left h3 (by positivity)
          _ ≤ (2 : ℝ) ^ ((j : ℝ) + 2) * (2 : ℝ) ^ ((j : ℝ) + 2) :=
              mul_le_mul h2 h2 (by positivity) (by positivity)
          _ = (2 : ℝ) ^ (2 * ((j : ℝ) + 2)) := by rw [← Real.rpow_add two_pos]; ring_nf
      have hNN : (N (j + 1) : ℝ) * N j ≤ (2 : ℝ) ^ ((1 + ε) * (c1 + c2)) := by
        calc (N (j + 1) : ℝ) * N j ≤ (2 : ℝ) ^ ((1 + ε) * c1) * (2 : ℝ) ^ ((1 + ε) * c2) :=
              mul_le_mul hN1 hN2 (Nat.cast_nonneg _) (by positivity)
          _ = (2 : ℝ) ^ ((1 + ε) * (c1 + c2)) := by rw [← Real.rpow_add two_pos]; ring_nf
      calc ((M (j + 2) - L (j + 2) : ℕ) : ℝ)
          ≤ ((j : ℝ) + 2) * ((j : ℝ) + 1) * ((N (j + 1) : ℝ) * N j) := h1r
        _ ≤ (2 : ℝ) ^ (2 * ((j : ℝ) + 2)) * (2 : ℝ) ^ ((1 + ε) * (c1 + c2)) :=
            mul_le_mul hpoly hNN (by positivity) (by positivity)
        _ = (2 : ℝ) ^ ((2 * ((j : ℝ) + 2)) + (1 + ε) * (c1 + c2)) := by rw [← Real.rpow_add two_pos]
    have hMge : (2 : ℝ) ^ c ≤ (M (j + 2) : ℝ) := by
      have : (2 : ℝ) ^ ((j + 2).choose ((j + 2) / 2)) ≤ M (j + 2) := by exact_mod_cast hL.trans hLM
      rwa [hc, Real.rpow_natCast]
    have hMpos : (0 : ℝ) < M (j + 2) := lt_of_lt_of_le (by positivity) hMge
    have u1 : Real.logb 2 ((M (j + 2) - L (j + 2) : ℕ) : ℝ) ≤ 2 * ((j : ℝ) + 2) + (1 + ε) * (c1 + c2) := by
      have := Real.logb_le_logb_of_le (b := 2) (by norm_num) hDpos hDle
      rwa [Real.logb_rpow (by norm_num) (by norm_num)] at this
    have u2 : c ≤ Real.logb 2 (M (j + 2) : ℝ) := by
      have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hMge
      rwa [Real.logb_rpow (by norm_num) (by norm_num)] at this
    have hjsq : 2 * ((j : ℝ) + 2) ≤ ε * c := by
      have : ((j + 2 : ℕ) : ℝ) ^ 2 ≤ ε * c := hsq
      push_cast at this
      have : (0 : ℝ) ≤ (j : ℝ) * ((j : ℝ) + 2) := by positivity
      linarith
    rw [div_lt_iff₀ hcpos, Real.logb_div hDpos.ne' hMpos.ne']
    exact upper_core hcpos (Nat.cast_nonneg j) hε0 hε1 hε2 u1 u2 hjsq hbk hjε

set_option maxHeartbeats 400000 in
/-- **Theorem B′ for ε₂ = n!·a/L − 1** (conditional on Alekseev's upper bound). -/
theorem thmBprime_a (hA : AlekseevStrong) :
    Tendsto (fun n : ℕ => Real.logb 2 (((n.factorial * a n - L n : ℕ) : ℝ) / L n) / (n.choose (n / 2) : ℝ))
      atTop (𝓝 (-1 / 4)) := by
  rw [tendsto_order]
  constructor
  · intro x hx
    set ε := min ((-1 / 4 - x) / 4) (1 / 4) with hε
    have hε0 : 0 < ε := lt_min (by linarith) (by norm_num)
    have hε1 : ε ≤ (-1 / 4 - x) / 4 := min_le_left _ _
    have hε2 : ε ≤ 1 / 4 := min_le_right _ _
    obtain ⟨j0, hj0⟩ := exists_nat_gt (1 / ε)
    filter_upwards [hA ε hε0, eventually_ge_atTop (2 * j0 + 8)] with n hN hn
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
    have hge := fact_mul_a_ge (j + 2) (j / 2) (by omega) (by omega)
    rw [show j + 2 - 2 = j by omega] at hge
    have hL := two_pow_choose_le_L (j + 2) ((j + 2) / 2) (by omega) (by omega)
    have hLM := L_le_M (j + 2)
    have hMN := M_le_N (j + 2)
    set c : ℝ := ((j + 2).choose ((j + 2) / 2) : ℝ) with hc
    set c2 : ℝ := (j.choose (j / 2) : ℝ) with hc2
    set c3 : ℝ := (j.choose (j / 2 + 1) : ℝ) with hc3
    have hcpos : 0 < c := by rw [hc]; exact_mod_cast Nat.choose_pos (Nat.div_le_self _ 2)
    obtain ⟨-, h4⟩ := choose_mid_bookkeeping j
    have hc20 : (0 : ℝ) ≤ c2 := Nat.cast_nonneg _
    have hD : 2 ^ (j.choose (j / 2 + 1) + 2 * j.choose (j / 2)) ≤ (j + 2).factorial * a (j + 2) - L (j + 2) := by
      have hc2' : 0 < (j + 2).choose 2 := Nat.choose_pos (by omega)
      have := Nat.le_mul_of_pos_left (2 ^ (j.choose (j / 2 + 1) + 2 * j.choose (j / 2))) hc2'
      omega
    have hDr : (2 : ℝ) ^ (j.choose (j / 2 + 1) + 2 * j.choose (j / 2)) ≤
        (((j + 2).factorial * a (j + 2) - L (j + 2) : ℕ) : ℝ) := by exact_mod_cast hD
    have hDpos : (0 : ℝ) < (((j + 2).factorial * a (j + 2) - L (j + 2) : ℕ) : ℝ) :=
      lt_of_lt_of_le (by positivity) hDr
    have hLr : (L (j + 2) : ℝ) ≤ (2 : ℝ) ^ ((1 + ε) * c) := by
      have : (L (j + 2) : ℝ) ≤ N (j + 2) := by exact_mod_cast hLM.trans hMN
      exact this.trans hN
    have hLpos : (0 : ℝ) < L (j + 2) := by
      have : (2 : ℝ) ^ ((j + 2).choose ((j + 2) / 2)) ≤ L (j + 2) := by exact_mod_cast hL
      exact lt_of_lt_of_le (by positivity) this
    have l1 : c3 + 2 * c2 ≤ Real.logb 2 (((j + 2).factorial * a (j + 2) - L (j + 2) : ℕ) : ℝ) := by
      have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hDr
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this
      push_cast at this; rw [hc2, hc3]; linarith
    have l2 : Real.logb 2 (L (j + 2) : ℝ) ≤ (1 + ε) * c := by
      have := Real.logb_le_logb_of_le (b := 2) (by norm_num) hLpos hLr
      rwa [Real.logb_rpow (by norm_num) (by norm_num)] at this
    have hc3le : (1 - ε) * c2 ≤ c3 := by
      have hge' := choose_mid_succ_ge j
      have hger : ((j / 2 : ℕ) : ℝ) * c2 ≤ (((j / 2 : ℕ) : ℝ) + 1) * c3 := by
        rw [hc2, hc3]; exact_mod_cast hge'
      have hk : (1 / ε) < ((j / 2 : ℕ) : ℝ) := by
        have : (j0 : ℝ) ≤ ((j / 2 : ℕ) : ℝ) := by exact_mod_cast (show j0 ≤ j / 2 by omega)
        linarith
      have hk1 : 1 ≤ ε * ((j / 2 : ℕ) : ℝ) := by
        have := (div_lt_iff₀ hε0).1 hk; linarith
      have hk0 : (0 : ℝ) < ((j / 2 : ℕ) : ℝ) + 1 := by positivity
      have q1 : 1 * c2 ≤ (ε * ((j / 2 : ℕ) : ℝ)) * c2 := mul_le_mul_of_nonneg_right hk1 hc20
      have q2 : 0 ≤ ε * c2 := by positivity
      have : (((j / 2 : ℕ) : ℝ) + 1) * ((1 - ε) * c2) ≤ (((j / 2 : ℕ) : ℝ) + 1) * c3 := by linarith
      exact le_of_mul_le_mul_left this hk0
    have p1 : (3 - ε) * (c / 4) ≤ (3 - ε) * c2 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have p2 : ε * c ≤ (-1 / 4 - x) / 4 * c := mul_le_mul_of_nonneg_right hε1 hcpos.le
    have p3 : 0 < (-1 / 4 - x) * c := mul_pos (by linarith) hcpos
    rw [lt_div_iff₀ hcpos, Real.logb_div hDpos.ne' hLpos.ne']
    linarith
  · intro x hx
    set ε := min ((x + 1 / 4) / 4) (1 / 4) with hε
    have hε0 : 0 < ε := lt_min (by linarith) (by norm_num)
    have hε1 : ε ≤ (x + 1 / 4) / 4 := min_le_left _ _
    have hε2 : ε ≤ 1 / 4 := min_le_right _ _
    obtain ⟨m0, hm0⟩ := eventually_atTop.1 (hA ε hε0)
    obtain ⟨j0, hj0⟩ := exists_nat_gt (2 / ε)
    filter_upwards [sq_le_mul_choose_mid ε hε0, eventually_ge_atTop (m0 + j0 + 6)] with n hsq hn
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
    have hge := fact_mul_a_ge (j + 2) (j / 2) (by omega) (by omega)
    have hDpos : (0 : ℝ) < (((j + 2).factorial * a (j + 2) - L (j + 2) : ℕ) : ℝ) := by
      have h0 : 0 < (j + 2).choose 2 * 2 ^ ((j + 2 - 2).choose (j / 2 + 1) + 2 * (j + 2 - 2).choose (j / 2)) :=
        Nat.mul_pos (Nat.choose_pos (by omega)) (by positivity)
      have : 0 < (j + 2).factorial * a (j + 2) - L (j + 2) := by omega
      exact_mod_cast this
    have hle := fact_mul_a_le (j + 2)
    rw [show j + 2 - 1 = j + 1 by omega, show j + 2 - 2 = j by omega] at hle
    have hL := two_pow_choose_le_L (j + 2) ((j + 2) / 2) (by omega) (by omega)
    set c : ℝ := ((j + 2).choose ((j + 2) / 2) : ℝ) with hc
    set c1 : ℝ := ((j + 1).choose ((j + 1) / 2) : ℝ) with hc1
    set c2 : ℝ := (j.choose (j / 2) : ℝ) with hc2
    have hcpos : 0 < c := by rw [hc]; exact_mod_cast Nat.choose_pos (Nat.div_le_self _ 2)
    obtain ⟨hbk, -⟩ := choose_mid_bookkeeping j
    have hN1 : (N (j + 1) : ℝ) ≤ (2 : ℝ) ^ ((1 + ε) * c1) := hm0 (j + 1) (by omega)
    have hN2 : (N j : ℝ) ≤ (2 : ℝ) ^ ((1 + ε) * c2) := hm0 j (by omega)
    have hj : (2 / ε) < (j : ℝ) + 1 := by
      have : (j0 : ℝ) ≤ j := by exact_mod_cast (show j0 ≤ j by omega)
      linarith
    have hjε : 2 ≤ ε * ((j : ℝ) + 1) := by
      have := (div_lt_iff₀ hε0).1 hj; linarith
    have hDle : (((j + 2).factorial * a (j + 2) - L (j + 2) : ℕ) : ℝ) ≤
        (2 : ℝ) ^ (((j : ℝ) + 2) ^ 2 + (1 + ε) * (c1 + c2)) := by
      have hf : (j + 2).factorial ≤ 2 ^ ((j + 2) * (j + 2)) := by
        calc (j + 2).factorial ≤ (j + 2) ^ (j + 2) := Nat.factorial_le_pow _
          _ ≤ (2 ^ (j + 2)) ^ (j + 2) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
          _ = 2 ^ ((j + 2) * (j + 2)) := by rw [← pow_mul]
      have h1 : (j + 2).factorial * a (j + 2) - L (j + 2) ≤ 2 ^ ((j + 2) * (j + 2)) * (N (j + 1) * N j) := by
        have : ((j + 2).factorial - 1) * (N (j + 1) * N j) ≤ 2 ^ ((j + 2) * (j + 2)) * (N (j + 1) * N j) :=
          Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans hf)
        omega
      have h1r : (((j + 2).factorial * a (j + 2) - L (j + 2) : ℕ) : ℝ) ≤
          (2 : ℝ) ^ ((j + 2) * (j + 2)) * ((N (j + 1) : ℝ) * N j) := by exact_mod_cast h1
      have hpow : (2 : ℝ) ^ ((j + 2) * (j + 2)) = (2 : ℝ) ^ (((j : ℝ) + 2) ^ 2) := by
        rw [← Real.rpow_natCast]; push_cast; ring_nf
      have hNN : (N (j + 1) : ℝ) * N j ≤ (2 : ℝ) ^ ((1 + ε) * (c1 + c2)) := by
        calc (N (j + 1) : ℝ) * N j ≤ (2 : ℝ) ^ ((1 + ε) * c1) * (2 : ℝ) ^ ((1 + ε) * c2) :=
              mul_le_mul hN1 hN2 (Nat.cast_nonneg _) (by positivity)
          _ = (2 : ℝ) ^ ((1 + ε) * (c1 + c2)) := by rw [← Real.rpow_add two_pos]; ring_nf
      calc (((j + 2).factorial * a (j + 2) - L (j + 2) : ℕ) : ℝ)
          ≤ (2 : ℝ) ^ ((j + 2) * (j + 2)) * ((N (j + 1) : ℝ) * N j) := h1r
        _ ≤ (2 : ℝ) ^ (((j : ℝ) + 2) ^ 2) * (2 : ℝ) ^ ((1 + ε) * (c1 + c2)) := by
            rw [hpow]; exact mul_le_mul_of_nonneg_left hNN (by positivity)
        _ = (2 : ℝ) ^ (((j : ℝ) + 2) ^ 2 + (1 + ε) * (c1 + c2)) := by rw [← Real.rpow_add two_pos]
    have hLge : (2 : ℝ) ^ c ≤ (L (j + 2) : ℝ) := by
      have : (2 : ℝ) ^ ((j + 2).choose ((j + 2) / 2)) ≤ L (j + 2) := by exact_mod_cast hL
      rwa [hc, Real.rpow_natCast]
    have hLpos : (0 : ℝ) < L (j + 2) := lt_of_lt_of_le (by positivity) hLge
    have u1 : Real.logb 2 (((j + 2).factorial * a (j + 2) - L (j + 2) : ℕ) : ℝ) ≤
        ((j : ℝ) + 2) ^ 2 + (1 + ε) * (c1 + c2) := by
      have := Real.logb_le_logb_of_le (b := 2) (by norm_num) hDpos hDle
      rwa [Real.logb_rpow (by norm_num) (by norm_num)] at this
    have u2 : c ≤ Real.logb 2 (L (j + 2) : ℝ) := by
      have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hLge
      rwa [Real.logb_rpow (by norm_num) (by norm_num)] at this
    have hjsq : ((j : ℝ) + 2) ^ 2 ≤ ε * c := by
      have : ((j + 2 : ℕ) : ℝ) ^ 2 ≤ ε * c := hsq
      push_cast at this; exact this
    rw [div_lt_iff₀ hcpos, Real.logb_div hDpos.ne' hLpos.ne']
    exact upper_core hcpos (Nat.cast_nonneg j) hε0 hε1 hε2 u1 u2 hjsq hbk hjε

theorem thmBprime_M_of_BW (h : BaloghWagnerUpper) :
    Tendsto (fun n : ℕ => Real.logb 2 (((M n - L n : ℕ) : ℝ) / M n) / (n.choose (n / 2) : ℝ))
      atTop (𝓝 (-1 / 4)) := thmBprime_M (alekseevStrong_of_BW h)

theorem thmBprime_a_of_BW (h : BaloghWagnerUpper) :
    Tendsto (fun n : ℕ => Real.logb 2 (((n.factorial * a n - L n : ℕ) : ℝ) / L n) / (n.choose (n / 2) : ℝ))
      atTop (𝓝 (-1 / 4)) := thmBprime_a (alekseevStrong_of_BW h)

end thmBprime


/-! ## Theorem C (conditional): almost all T1 systems contain every set of size ≤ k

Plain-language reading:
* `exists_dep_of_not_mem` : if a Moore family `F` misses `X`, some `c ∉ X` lies in every member of `F` containing `X`
  (take `c` in the closure of `X` but not in `X`).
* `card_missing_le` : the T1 systems on `Fin n` that miss some set of size ≤ k number at most
  `Σ_{j ≤ k} C(n,j)·n·N(n − (j+1))^(2^(j+1) − 1)` (union bound over `X` and `c`, with `card_dep_set_le`).
* `choose_mid_sub_le` : `2^t·(n − t + 1)·c(n − t) ≤ (n + 1)·c(n)` for `t ≤ n`, `c(m) = C(m, ⌊m/2⌋)`.
* `thmC_term` : assuming `AlekseevStrong`, for each fixed `j`, `C(n,j)·n·N(n − (j+1))^(2^(j+1) − 1) / L(n) → 0`.
* `thmC_of_alekseev` / `thmC_of_BW` : for each fixed `k`, the fraction of T1 systems on `n` points that miss some set of
  size ≤ k tends to 0 (Theorem C). In Davis' terms: for almost all of his configurations, no X_i lies in the union of
  k other X_j.
-/

section thmC
open Filter Topology

lemma exists_dep_of_not_mem {α : Type*} [DecidableEq α] [Fintype α] {F : Finset (Finset α)}
    (hF : InterClosed F) (hu : (univ : Finset α) ∈ F) {X : Finset α} (hX : X ∉ F) :
    ∃ c, c ∉ X ∧ ∀ Y ∈ F, X ⊆ Y → c ∈ Y := by
  set Z := (F.filter (fun Y => X ⊆ Y)).inf id with hZdef
  have hZ : Z ∈ F := inf_mem_of_interClosed hF hu _ (filter_subset _ _)
  have hXZ : X ⊆ Z := Finset.le_inf (fun Y hY => (mem_filter.1 hY).2)
  obtain ⟨c, hcZ, hcX⟩ : ∃ c, c ∈ Z ∧ c ∉ X := by
    by_contra h
    push Not at h
    have hEq : X = Z := Subset.antisymm hXZ (fun c hc => h c hc)
    exact hX (by rw [hEq]; exact hZ)
  refine ⟨c, hcX, fun Y hY hXY => ?_⟩
  have : Z ⊆ Y := Finset.inf_le (f := id) (mem_filter.2 ⟨hY, hXY⟩)
  exact this hcZ

theorem card_missing_le (n k : ℕ) :
    ((T1Fam (Fin n)).filter (fun F => ∃ X : Finset (Fin n), X.card ≤ k ∧ X ∉ F)).card ≤
      ∑ j ∈ range (k + 1), n.choose j * n * N (n - (j + 1)) ^ (2 ^ (j + 1) - 1) := by
  classical
  let D : Finset (Fin n) → Fin n → Finset (Finset (Finset (Fin n))) := fun X c =>
    (ICFam (Fin n)).filter (fun F => ∀ Y ∈ F, X ⊆ Y → c ∈ Y)
  have hsub : (T1Fam (Fin n)).filter (fun F => ∃ X : Finset (Fin n), X.card ≤ k ∧ X ∉ F) ⊆
      (range (k + 1)).biUnion (fun j => (powersetCard j (univ : Finset (Fin n))).biUnion
        (fun X => (univ \ X).biUnion (fun c => D X c))) := by
    intro F hF
    rw [mem_filter] at hF
    obtain ⟨hT, X, hXk, hXF⟩ := hF
    have hT' : IsT1 F := by simpa [T1Fam] using hT
    obtain ⟨c, hcX, hdep⟩ := exists_dep_of_not_mem hT'.1 hT'.2.1 hXF
    rw [mem_biUnion]
    refine ⟨X.card, mem_range.2 (by omega), ?_⟩
    rw [mem_biUnion]
    refine ⟨X, mem_powersetCard.2 ⟨subset_univ _, rfl⟩, ?_⟩
    rw [mem_biUnion]
    refine ⟨c, Finset.mem_sdiff.2 ⟨mem_univ _, hcX⟩, ?_⟩
    simp only [D, ICFam, mem_filter, mem_univ, true_and]
    exact ⟨hT'.1, hdep⟩
  calc _ ≤ _ := card_le_card hsub
    _ ≤ ∑ j ∈ range (k + 1), ((powersetCard j (univ : Finset (Fin n))).biUnion
          (fun X => (univ \ X).biUnion (fun c => D X c))).card := card_biUnion_le
    _ ≤ ∑ j ∈ range (k + 1), n.choose j * n * N (n - (j + 1)) ^ (2 ^ (j + 1) - 1) := by
        apply sum_le_sum
        intro j _
        calc _ ≤ ∑ X ∈ powersetCard j (univ : Finset (Fin n)), ((univ \ X).biUnion (fun c => D X c)).card :=
              card_biUnion_le
          _ ≤ ∑ X ∈ powersetCard j (univ : Finset (Fin n)), n * N (n - (j + 1)) ^ (2 ^ (j + 1) - 1) := by
              apply sum_le_sum
              intro X hX
              have hXc : X.card = j := (mem_powersetCard.1 hX).2
              calc _ ≤ ∑ c ∈ univ \ X, (D X c).card := card_biUnion_le
                _ ≤ ∑ c ∈ univ \ X, N (n - (j + 1)) ^ (2 ^ (j + 1) - 1) := by
                    apply sum_le_sum
                    intro c hc
                    have := card_dep_set_le X c (Finset.mem_sdiff.1 hc).2
                    rwa [Fintype.card_fin, hXc] at this
                _ = (univ \ X).card * N (n - (j + 1)) ^ (2 ^ (j + 1) - 1) := by rw [sum_const, smul_eq_mul]
                _ ≤ n * N (n - (j + 1)) ^ (2 ^ (j + 1) - 1) := by
                    apply Nat.mul_le_mul_right
                    calc (univ \ X).card ≤ (univ : Finset (Fin n)).card := card_le_card sdiff_subset
                      _ = n := by rw [card_univ, Fintype.card_fin]
          _ = n.choose j * n * N (n - (j + 1)) ^ (2 ^ (j + 1) - 1) := by
              rw [sum_const, smul_eq_mul, card_powersetCard, card_univ, Fintype.card_fin, mul_assoc]

lemma choose_mid_sub_le (n t : ℕ) (ht : t ≤ n) :
    2 ^ t * (n - t + 1) * (n - t).choose ((n - t) / 2) ≤ (n + 1) * n.choose (n / 2) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ih' := ih (by omega)
    obtain ⟨-, h2⟩ := choose_mid_succ_le (n - (t + 1))
    rw [show n - (t + 1) + 1 = n - t by omega, show n - (t + 1) + 2 = n - t + 1 by omega] at h2
    calc 2 ^ (t + 1) * (n - (t + 1) + 1) * (n - (t + 1)).choose ((n - (t + 1)) / 2)
        = 2 ^ t * (2 * (n - t) * (n - (t + 1)).choose ((n - (t + 1)) / 2)) := by
          rw [show n - (t + 1) + 1 = n - t by omega]; ring
      _ ≤ 2 ^ t * ((n - t + 1) * (n - t).choose ((n - t) / 2)) := Nat.mul_le_mul_left _ h2
      _ = 2 ^ t * (n - t + 1) * (n - t).choose ((n - t) / 2) := by ring
      _ ≤ _ := ih'

/-- The exponent bookkeeping for Theorem C (real numbers; `u = 1/P`). -/
lemma expC_core {P u ci c nn j : ℝ} (hu : u * P = 1) (hu0 : 0 < u) (hu1 : u ≤ 1) (hc : 0 ≤ c)
    (hnj : 0 < nn - j) (hH : P * (nn - j) * ci ≤ (nn + 1) * c) (hl : nn + 1 ≤ (nn - j) * (1 + u / 4)) :
    (1 + u / 4) * ((P - 1) * ci) ≤ (1 - u / 4) * c := by
  have h1 : P * ci ≤ (1 + u / 4) * c := by
    have : (nn - j) * (P * ci) ≤ (nn - j) * ((1 + u / 4) * c) := by
      calc (nn - j) * (P * ci) = P * (nn - j) * ci := by ring
        _ ≤ (nn + 1) * c := hH
        _ ≤ (nn - j) * (1 + u / 4) * c := mul_le_mul_of_nonneg_right hl hc
        _ = (nn - j) * ((1 + u / 4) * c) := by ring
    exact le_of_mul_le_mul_left this hnj
  have h2 : (P - 1) * ci = (1 - u) * (P * ci) := by
    have e : u * P * ci = ci := by rw [hu, one_mul]
    rw [show (1 - u) * (P * ci) = P * ci - u * P * ci by ring, e]; ring
  have h3 : (1 + u / 4) * (1 - u) * (P * ci) ≤ (1 + u / 4) * (1 - u) * ((1 + u / 4) * c) :=
    mul_le_mul_of_nonneg_left h1 (by nlinarith)
  have h4 : (1 + u / 4) * (1 - u) * (1 + u / 4) ≤ 1 - u / 4 := by
    nlinarith [mul_pos hu0 (mul_pos hu0 hu0), mul_pos hu0 hu0]
  have h5 : (1 + u / 4) * (1 - u) * (1 + u / 4) * c ≤ (1 - u / 4) * c := mul_le_mul_of_nonneg_right h4 hc
  calc (1 + u / 4) * ((P - 1) * ci) = (1 + u / 4) * (1 - u) * (P * ci) := by rw [h2]; ring
    _ ≤ (1 + u / 4) * (1 - u) * ((1 + u / 4) * c) := h3
    _ = (1 + u / 4) * (1 - u) * (1 + u / 4) * c := by ring
    _ ≤ _ := h5

set_option maxHeartbeats 400000 in
theorem thmC_term (hA : AlekseevStrong) (j : ℕ) :
    Tendsto (fun n : ℕ => ((n.choose j * n * N (n - (j + 1)) ^ (2 ^ (j + 1) - 1) : ℕ) : ℝ) / L n)
      atTop (𝓝 0) := by
  set P : ℝ := (2 : ℝ) ^ (j + 1) with hPdef
  have hP2 : 2 ≤ P := by
    rw [hPdef]
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  set u : ℝ := 1 / P with hu
  have hu0 : 0 < u := by rw [hu]; positivity
  have huP : u * P = 1 := by rw [hu]; field_simp
  have hu1 : u ≤ 1 := by rw [hu, div_le_one (by linarith)]; linarith
  obtain ⟨m0, hm0⟩ := eventually_atTop.1 (hA (u / 4) (by positivity))
  obtain ⟨n1, hn1⟩ := exists_nat_gt (4 * ((j : ℝ) + 1) / u)
  have hbound : ∀ᶠ n : ℕ in atTop,
      ((n.choose j * n * N (n - (j + 1)) ^ (2 ^ (j + 1) - 1) : ℕ) : ℝ) / L n ≤ 1 / n := by
    filter_upwards [sq_le_mul_choose_mid (u / 12) (by positivity),
      eventually_ge_atTop (m0 + n1 + j + 4)] with n hsq hn
    set c : ℝ := (n.choose (n / 2) : ℝ) with hc
    set ci : ℝ := ((n - (j + 1)).choose ((n - (j + 1)) / 2) : ℝ) with hci
    have hc0 : 0 ≤ c := Nat.cast_nonneg _
    have hci0 : 0 ≤ ci := Nat.cast_nonneg _
    have hnr : (4 : ℝ) ≤ n := by exact_mod_cast (show 4 ≤ n by omega)
    -- the binomial step
    have hH : P * ((n : ℝ) - j) * ci ≤ ((n : ℝ) + 1) * c := by
      have h := choose_mid_sub_le n (j + 1) (by omega)
      rw [show n - (j + 1) + 1 = n - j by omega] at h
      have hr : ((2 ^ (j + 1) * (n - j) * (n - (j + 1)).choose ((n - (j + 1)) / 2) : ℕ) : ℝ) ≤
          (((n + 1) * n.choose (n / 2) : ℕ) : ℝ) := by exact_mod_cast h
      have hnj' : ((n - j : ℕ) : ℝ) = (n : ℝ) - j := by
        rw [Nat.cast_sub (by omega)]
      push_cast [hnj'] at hr
      rw [hPdef, hci, hc]; linarith
    have hnj : (0 : ℝ) < (n : ℝ) - j := by
      have : (j : ℝ) + 1 ≤ n := by exact_mod_cast (show j + 1 ≤ n by omega)
      linarith
    have hl : (n : ℝ) + 1 ≤ ((n : ℝ) - j) * (1 + u / 4) := by
      have h1 : 4 * ((j : ℝ) + 1) / u < (n : ℝ) - j := by
        have : (n1 : ℝ) + j ≤ n := by exact_mod_cast (show n1 + j ≤ n by omega)
        linarith
      have h2 : 4 * ((j : ℝ) + 1) < ((n : ℝ) - j) * u := (div_lt_iff₀ hu0).1 h1
      nlinarith
    have hexp := expC_core huP hu0 hu1 hc0 hnj hH hl
    -- N(n − (j+1))^(2^(j+1) − 1) ≤ 2^((1 + u/4)·((P − 1)·ci))
    have hN : (N (n - (j + 1)) : ℝ) ≤ (2 : ℝ) ^ ((1 + u / 4) * ci) := hm0 _ (by omega)
    have hcastP : (((2 ^ (j + 1) - 1 : ℕ)) : ℝ) = P - 1 := by
      rw [Nat.cast_sub (Nat.one_le_two_pow), hPdef]; push_cast; ring
    have hT : ((N (n - (j + 1)) ^ (2 ^ (j + 1) - 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((1 + u / 4) * ((P - 1) * ci)) := by
      push_cast
      calc (N (n - (j + 1)) : ℝ) ^ (2 ^ (j + 1) - 1) ≤ ((2 : ℝ) ^ ((1 + u / 4) * ci)) ^ (2 ^ (j + 1) - 1) :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hN _
        _ = (2 : ℝ) ^ ((1 + u / 4) * ci * (((2 ^ (j + 1) - 1 : ℕ)) : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        _ = (2 : ℝ) ^ ((1 + u / 4) * ((P - 1) * ci)) := by rw [hcastP]; ring_nf
    -- C(n,j)·n ≤ 2^(2n)
    have hCn : ((n.choose j * n : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * (n : ℝ)) := by
      have h1 : n.choose j * n ≤ 2 ^ n * 2 ^ n :=
        Nat.mul_le_mul (Nat.choose_le_two_pow n j) Nat.lt_two_pow_self.le
      have h2 : ((n.choose j * n : ℕ) : ℝ) ≤ ((2 ^ n * 2 ^ n : ℕ) : ℝ) := by exact_mod_cast h1
      calc ((n.choose j * n : ℕ) : ℝ) ≤ ((2 ^ n * 2 ^ n : ℕ) : ℝ) := h2
        _ = (2 : ℝ) ^ (2 * (n : ℝ)) := by
            push_cast
            rw [← pow_add, ← Real.rpow_natCast]; push_cast; ring_nf
    -- 3n ≤ (u/4)·c
    have h3n : 3 * (n : ℝ) ≤ u / 4 * c := by
      have : (n : ℝ) ^ 2 ≤ u / 12 * c := hsq
      nlinarith
    have hLge : (2 : ℝ) ^ c ≤ (L n : ℝ) := by
      have h := two_pow_choose_le_L n (n / 2) (by omega) (by omega)
      have : (2 : ℝ) ^ (n.choose (n / 2)) ≤ L n := by exact_mod_cast h
      rwa [hc, Real.rpow_natCast]
    have hLpos : (0 : ℝ) < L n := lt_of_lt_of_le (by positivity) hLge
    have hnpos : (0 : ℝ) < n := by linarith
    -- numerator ≤ 2^(2n + (1 − u/4) c) ≤ 2^(c − n)
    have hnum : ((n.choose j * n * N (n - (j + 1)) ^ (2 ^ (j + 1) - 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (c - n) := by
      have e : ((n.choose j * n * N (n - (j + 1)) ^ (2 ^ (j + 1) - 1) : ℕ) : ℝ) =
          ((n.choose j * n : ℕ) : ℝ) * ((N (n - (j + 1)) ^ (2 ^ (j + 1) - 1) : ℕ) : ℝ) := by push_cast; ring
      rw [e]
      calc ((n.choose j * n : ℕ) : ℝ) * ((N (n - (j + 1)) ^ (2 ^ (j + 1) - 1) : ℕ) : ℝ)
          ≤ (2 : ℝ) ^ (2 * (n : ℝ)) * (2 : ℝ) ^ ((1 + u / 4) * ((P - 1) * ci)) :=
            mul_le_mul hCn hT (Nat.cast_nonneg _) (by positivity)
        _ = (2 : ℝ) ^ (2 * (n : ℝ) + (1 + u / 4) * ((P - 1) * ci)) := by rw [← Real.rpow_add two_pos]
        _ ≤ (2 : ℝ) ^ (c - n) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    -- 2^(c − n)·n ≤ 2^c ≤ L
    have hfin : (2 : ℝ) ^ (c - n) * n ≤ (L n : ℝ) := by
      have hn2 : (n : ℝ) ≤ (2 : ℝ) ^ (n : ℝ) := by
        have : ((n : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast Nat.lt_two_pow_self.le
        push_cast at this; rwa [← Real.rpow_natCast] at this
      calc (2 : ℝ) ^ (c - n) * n ≤ (2 : ℝ) ^ (c - n) * (2 : ℝ) ^ (n : ℝ) :=
            mul_le_mul_of_nonneg_left hn2 (by positivity)
        _ = (2 : ℝ) ^ c := by rw [← Real.rpow_add two_pos]; ring_nf
        _ ≤ L n := hLge
    rw [div_le_div_iff₀ hLpos hnpos, one_mul]
    calc ((n.choose j * n * N (n - (j + 1)) ^ (2 ^ (j + 1) - 1) : ℕ) : ℝ) * n ≤ (2 : ℝ) ^ (c - n) * n :=
          mul_le_mul_of_nonneg_right hnum hnpos.le
      _ ≤ L n := hfin
  have hz : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz ?_ hbound
  filter_upwards with n
  positivity

/-- **Theorem C, conditional on Alekseev's upper bound.** -/
theorem thmC_of_alekseev (hA : AlekseevStrong) (k : ℕ) :
    Tendsto (fun n : ℕ => (((T1Fam (Fin n)).filter
      (fun F => ∃ X : Finset (Fin n), X.card ≤ k ∧ X ∉ F)).card : ℝ) / L n) atTop (𝓝 0) := by
  have hsum : Tendsto (fun n : ℕ => ∑ j ∈ range (k + 1),
      ((n.choose j * n * N (n - (j + 1)) ^ (2 ^ (j + 1) - 1) : ℕ) : ℝ) / L n) atTop (𝓝 0) := by
    have := tendsto_finsetSum (range (k + 1)) (fun j _ => thmC_term hA j)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun n => by positivity) (fun n => ?_)
  show _ ≤ ∑ j ∈ range (k + 1), ((n.choose j * n * N (n - (j + 1)) ^ (2 ^ (j + 1) - 1) : ℕ) : ℝ) / L n
  rw [← sum_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast card_missing_le n k

/-- **Theorem C, conditional on Balogh–Wagner.** -/
theorem thmC_of_BW (h : BaloghWagnerUpper) (k : ℕ) :
    Tendsto (fun n : ℕ => (((T1Fam (Fin n)).filter
      (fun F => ∃ X : Finset (Fin n), X.card ≤ k ∧ X ∉ F)).card : ℝ) / L n) atTop (𝓝 0) :=
  thmC_of_alekseev (alekseevStrong_of_BW h) k

end thmC


/-! ## Theorem C for classes (Davis' lattices), conditional on Alekseev's upper bound

Plain-language reading of `thmC_class_of_alekseev hA k`: assume the upper half of Alekseev's theorem
(`AlekseevStrong`). Fix k. Among the a(n) S_n-classes of T1 closure systems on n points (= Davis' lattices,
`davisCount_eq_a`), the fraction of classes containing a system that misses some set of size ≤ k tends to 0.
Missing a set of size ≤ k is invariant under relabelling, so such a class consists entirely of such systems.
The labelled version is `thmC_of_alekseev`; the class version needs the bad fraction to beat n!, which
`thmC_term_fact` provides (the term bound is 2^(c − n² − n) rather than 2^(c − n)). -/

section thmCclass
open Filter Topology Pointwise

/-- The S_n-classes of T1 closure systems on `Fin n` containing a system that misses some set of size ≤ k. -/
def badClasses (n k : ℕ) : Set (MulAction.orbitRel.Quotient (Equiv.Perm (Fin n)) (t1Sub (Fin n))) :=
  {q | ∃ x : t1Sub (Fin n),
    (Quotient.mk _ x : MulAction.orbitRel.Quotient (Equiv.Perm (Fin n)) (t1Sub (Fin n))) = q ∧
      ∃ X : Finset (Fin n), X.card ≤ k ∧ X ∉ x.1}

lemma card_badClasses_le (n k : ℕ) :
    Nat.card (badClasses n k) ≤
      ((T1Fam (Fin n)).filter (fun F => ∃ X : Finset (Fin n), X.card ≤ k ∧ X ∉ F)).card := by
  classical
  set B := (T1Fam (Fin n)).filter (fun F => ∃ X : Finset (Fin n), X.card ≤ k ∧ X ∉ F) with hB
  have h1 : ∀ y : {F // F ∈ B}, IsT1 y.1 := by
    intro y
    have := y.2
    simp only [hB, T1Fam, mem_filter, mem_univ, true_and] at this
    exact this.1
  have h2 : ∀ y : {F // F ∈ B}, ∃ X : Finset (Fin n), X.card ≤ k ∧ X ∉ y.1 := by
    intro y
    have := y.2
    simp only [hB, T1Fam, mem_filter, mem_univ, true_and] at this
    exact this.2
  let f : {F // F ∈ B} → badClasses n k := fun y =>
    ⟨Quotient.mk _ (⟨y.1, h1 y⟩ : t1Sub (Fin n)), ⟨⟨y.1, h1 y⟩, rfl, h2 y⟩⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨q, x, rfl, X, hXk, hX⟩
    have hx : IsT1 x.1 := x.2
    refine ⟨⟨x.1, ?_⟩, rfl⟩
    simp only [hB, T1Fam, mem_filter, mem_univ, true_and]
    exact ⟨hx, X, hXk, hX⟩
  calc Nat.card (badClasses n k) ≤ Nat.card {F // F ∈ B} := Nat.card_le_card_of_surjective f hsurj
    _ = B.card := Nat.card_eq_finsetCard B

lemma fact_le_two_pow_sq (n : ℕ) : ((n.factorial : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ 2) := by
  have h1 : n.factorial ≤ n ^ n := Nat.factorial_le_pow n
  have h2 : n ^ n ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left Nat.lt_two_pow_self.le n
  have h3 : ((n.factorial : ℕ) : ℝ) ≤ (((2 ^ n) ^ n : ℕ) : ℝ) := by exact_mod_cast h1.trans h2
  calc ((n.factorial : ℕ) : ℝ) ≤ (((2 ^ n) ^ n : ℕ) : ℝ) := h3
    _ = (2 : ℝ) ^ ((n : ℝ) ^ 2) := by
        push_cast
        rw [← pow_mul, ← Real.rpow_natCast]; push_cast; ring_nf

set_option maxHeartbeats 400000 in
/-- The terms of `card_missing_le`, times n!, are still o(L(n)). -/
theorem thmC_term_fact (hA : AlekseevStrong) (j : ℕ) :
    Tendsto (fun n : ℕ => ((n.factorial : ℕ) : ℝ) *
      ((n.choose j * n * N (n - (j + 1)) ^ (2 ^ (j + 1) - 1) : ℕ) : ℝ) / L n) atTop (𝓝 0) := by
  set P : ℝ := (2 : ℝ) ^ (j + 1) with hPdef
  have hP2 : 2 ≤ P := by
    rw [hPdef]
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  set u : ℝ := 1 / P with hu
  have hu0 : 0 < u := by rw [hu]; positivity
  have huP : u * P = 1 := by rw [hu]; field_simp
  have hu1 : u ≤ 1 := by rw [hu, div_le_one (by linarith)]; linarith
  obtain ⟨m0, hm0⟩ := eventually_atTop.1 (hA (u / 4) (by positivity))
  obtain ⟨n1, hn1⟩ := exists_nat_gt (4 * ((j : ℝ) + 1) / u)
  have hbound : ∀ᶠ n : ℕ in atTop, ((n.factorial : ℕ) : ℝ) *
      ((n.choose j * n * N (n - (j + 1)) ^ (2 ^ (j + 1) - 1) : ℕ) : ℝ) / L n ≤ 1 / n := by
    filter_upwards [sq_le_mul_choose_mid (u / 12) (by positivity),
      eventually_ge_atTop (m0 + n1 + j + 4)] with n hsq hn
    set c : ℝ := (n.choose (n / 2) : ℝ) with hc
    set ci : ℝ := ((n - (j + 1)).choose ((n - (j + 1)) / 2) : ℝ) with hci
    have hc0 : 0 ≤ c := Nat.cast_nonneg _
    have hci0 : 0 ≤ ci := Nat.cast_nonneg _
    have hnr : (4 : ℝ) ≤ n := by exact_mod_cast (show 4 ≤ n by omega)
    have hH : P * ((n : ℝ) - j) * ci ≤ ((n : ℝ) + 1) * c := by
      have h := choose_mid_sub_le n (j + 1) (by omega)
      rw [show n - (j + 1) + 1 = n - j by omega] at h
      have hr : ((2 ^ (j + 1) * (n - j) * (n - (j + 1)).choose ((n - (j + 1)) / 2) : ℕ) : ℝ) ≤
          (((n + 1) * n.choose (n / 2) : ℕ) : ℝ) := by exact_mod_cast h
      have hnj' : ((n - j : ℕ) : ℝ) = (n : ℝ) - j := by
        rw [Nat.cast_sub (by omega)]
      push_cast [hnj'] at hr
      rw [hPdef, hci, hc]; linarith
    have hnj : (0 : ℝ) < (n : ℝ) - j := by
      have : (j : ℝ) + 1 ≤ n := by exact_mod_cast (show j + 1 ≤ n by omega)
      linarith
    have hl : (n : ℝ) + 1 ≤ ((n : ℝ) - j) * (1 + u / 4) := by
      have h1 : 4 * ((j : ℝ) + 1) / u < (n : ℝ) - j := by
        have : (n1 : ℝ) + j ≤ n := by exact_mod_cast (show n1 + j ≤ n by omega)
        linarith
      have h2 : 4 * ((j : ℝ) + 1) < ((n : ℝ) - j) * u := (div_lt_iff₀ hu0).1 h1
      nlinarith
    have hexp := expC_core huP hu0 hu1 hc0 hnj hH hl
    have hN : (N (n - (j + 1)) : ℝ) ≤ (2 : ℝ) ^ ((1 + u / 4) * ci) := hm0 _ (by omega)
    have hcastP : (((2 ^ (j + 1) - 1 : ℕ)) : ℝ) = P - 1 := by
      rw [Nat.cast_sub (Nat.one_le_two_pow), hPdef]; push_cast; ring
    have hT : ((N (n - (j + 1)) ^ (2 ^ (j + 1) - 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((1 + u / 4) * ((P - 1) * ci)) := by
      push_cast
      calc (N (n - (j + 1)) : ℝ) ^ (2 ^ (j + 1) - 1) ≤ ((2 : ℝ) ^ ((1 + u / 4) * ci)) ^ (2 ^ (j + 1) - 1) :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hN _
        _ = (2 : ℝ) ^ ((1 + u / 4) * ci * (((2 ^ (j + 1) - 1 : ℕ)) : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        _ = (2 : ℝ) ^ ((1 + u / 4) * ((P - 1) * ci)) := by rw [hcastP]; ring_nf
    have hCn : ((n.choose j * n : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * (n : ℝ)) := by
      have h1 : n.choose j * n ≤ 2 ^ n * 2 ^ n :=
        Nat.mul_le_mul (Nat.choose_le_two_pow n j) Nat.lt_two_pow_self.le
      have h2 : ((n.choose j * n : ℕ) : ℝ) ≤ ((2 ^ n * 2 ^ n : ℕ) : ℝ) := by exact_mod_cast h1
      calc ((n.choose j * n : ℕ) : ℝ) ≤ ((2 ^ n * 2 ^ n : ℕ) : ℝ) := h2
        _ = (2 : ℝ) ^ (2 * (n : ℝ)) := by
            push_cast
            rw [← pow_add, ← Real.rpow_natCast]; push_cast; ring_nf
    -- 3n² ≤ (u/4)·c, and 4n ≤ n²
    have h3n : 3 * (n : ℝ) ^ 2 ≤ u / 4 * c := by
      have : (n : ℝ) ^ 2 ≤ u / 12 * c := hsq
      linarith
    have hn4 : 4 * (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hLge : (2 : ℝ) ^ c ≤ (L n : ℝ) := by
      have h := two_pow_choose_le_L n (n / 2) (by omega) (by omega)
      have : (2 : ℝ) ^ (n.choose (n / 2)) ≤ L n := by exact_mod_cast h
      rwa [hc, Real.rpow_natCast]
    have hLpos : (0 : ℝ) < L n := lt_of_lt_of_le (by positivity) hLge
    have hnpos : (0 : ℝ) < n := by linarith
    -- numerator ≤ 2^(2n + (1 − u/4) c) ≤ 2^(c − n² − n)
    have hnum : ((n.choose j * n * N (n - (j + 1)) ^ (2 ^ (j + 1) - 1) : ℕ) : ℝ) ≤
        (2 : ℝ) ^ (c - (n : ℝ) ^ 2 - n) := by
      have e : ((n.choose j * n * N (n - (j + 1)) ^ (2 ^ (j + 1) - 1) : ℕ) : ℝ) =
          ((n.choose j * n : ℕ) : ℝ) * ((N (n - (j + 1)) ^ (2 ^ (j + 1) - 1) : ℕ) : ℝ) := by push_cast; ring
      rw [e]
      calc ((n.choose j * n : ℕ) : ℝ) * ((N (n - (j + 1)) ^ (2 ^ (j + 1) - 1) : ℕ) : ℝ)
          ≤ (2 : ℝ) ^ (2 * (n : ℝ)) * (2 : ℝ) ^ ((1 + u / 4) * ((P - 1) * ci)) :=
            mul_le_mul hCn hT (Nat.cast_nonneg _) (by positivity)
        _ = (2 : ℝ) ^ (2 * (n : ℝ) + (1 + u / 4) * ((P - 1) * ci)) := by rw [← Real.rpow_add two_pos]
        _ ≤ (2 : ℝ) ^ (c - (n : ℝ) ^ 2 - n) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    -- n!·2^(c − n² − n)·n ≤ 2^(n²)·2^(c − n² − n)·2^n = 2^c ≤ L
    have hfin : ((n.factorial : ℕ) : ℝ) * (2 : ℝ) ^ (c - (n : ℝ) ^ 2 - n) * n ≤ (L n : ℝ) := by
      have hn2 : (n : ℝ) ≤ (2 : ℝ) ^ (n : ℝ) := by
        have : ((n : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast Nat.lt_two_pow_self.le
        push_cast at this; rwa [← Real.rpow_natCast] at this
      have hf := fact_le_two_pow_sq n
      calc ((n.factorial : ℕ) : ℝ) * (2 : ℝ) ^ (c - (n : ℝ) ^ 2 - n) * n
          ≤ (2 : ℝ) ^ ((n : ℝ) ^ 2) * (2 : ℝ) ^ (c - (n : ℝ) ^ 2 - n) * (2 : ℝ) ^ (n : ℝ) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hf (by positivity)) hn2 (Nat.cast_nonneg _) (by positivity)
        _ = (2 : ℝ) ^ c := by rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; ring_nf
        _ ≤ L n := hLge
    rw [div_le_div_iff₀ hLpos hnpos, one_mul]
    calc ((n.factorial : ℕ) : ℝ) * ((n.choose j * n * N (n - (j + 1)) ^ (2 ^ (j + 1) - 1) : ℕ) : ℝ) * n
        ≤ ((n.factorial : ℕ) : ℝ) * (2 : ℝ) ^ (c - (n : ℝ) ^ 2 - n) * n :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnum (Nat.cast_nonneg _)) hnpos.le
      _ ≤ L n := hfin
  have hz : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz ?_ hbound
  filter_upwards with n
  positivity

/-- **Theorem C for classes (Davis' lattices), conditional on Alekseev's upper bound.** -/
theorem thmC_class_of_alekseev (hA : AlekseevStrong) (k : ℕ) :
    Tendsto (fun n : ℕ => (Nat.card (badClasses n k) : ℝ) / a n) atTop (𝓝 0) := by
  have hsum : Tendsto (fun n : ℕ => ∑ j ∈ range (k + 1), ((n.factorial : ℕ) : ℝ) *
      ((n.choose j * n * N (n - (j + 1)) ^ (2 ^ (j + 1) - 1) : ℕ) : ℝ) / L n) atTop (𝓝 0) := by
    have := tendsto_finsetSum (range (k + 1)) (fun j _ => thmC_term_fact hA j)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun n => by positivity) ?_
  filter_upwards [eventually_ge_atTop 4] with n hn
  have hLpos : (0 : ℝ) < L n := by
    have h := two_pow_choose_le_L n (n / 2) (by omega) (by omega)
    have : (0 : ℝ) < ((2 ^ n.choose (n / 2) : ℕ) : ℝ) := by positivity
    exact lt_of_lt_of_le this (by exact_mod_cast h)
  have hLa : (L n : ℝ) ≤ ((n.factorial : ℕ) : ℝ) * a n := by exact_mod_cast L_le_fact_mul_a n
  have hapos : (0 : ℝ) < a n := by
    have hne : (a n : ℝ) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hLa
      linarith
    exact lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hne)
  have hB : (Nat.card (badClasses n k) : ℝ) ≤
      (((T1Fam (Fin n)).filter (fun F => ∃ X : Finset (Fin n), X.card ≤ k ∧ X ∉ F)).card : ℝ) := by
    exact_mod_cast card_badClasses_le n k
  have hM : (((T1Fam (Fin n)).filter (fun F => ∃ X : Finset (Fin n), X.card ≤ k ∧ X ∉ F)).card : ℝ) ≤
      ∑ j ∈ range (k + 1), ((n.choose j * n * N (n - (j + 1)) ^ (2 ^ (j + 1) - 1) : ℕ) : ℝ) := by
    exact_mod_cast card_missing_le n k
  have hS0 : (0 : ℝ) ≤ ∑ j ∈ range (k + 1), ((n.choose j * n * N (n - (j + 1)) ^ (2 ^ (j + 1) - 1) : ℕ) : ℝ) :=
    Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  rw [← sum_div, ← mul_sum, div_le_div_iff₀ hapos hLpos]
  calc (Nat.card (badClasses n k) : ℝ) * L n
      ≤ (∑ j ∈ range (k + 1), ((n.choose j * n * N (n - (j + 1)) ^ (2 ^ (j + 1) - 1) : ℕ) : ℝ)) *
          (((n.factorial : ℕ) : ℝ) * a n) := mul_le_mul (hB.trans hM) hLa (Nat.cast_nonneg _) hS0
    _ = _ := by ring

/-- **Theorem C for classes, conditional on Balogh–Wagner.** -/
theorem thmC_class_of_BW (h : BaloghWagnerUpper) (k : ℕ) :
    Tendsto (fun n : ℕ => (Nat.card (badClasses n k) : ℝ) / a n) atTop (𝓝 0) :=
  thmC_class_of_alekseev (alekseevStrong_of_BW h) k

end thmCclass


/-! ## Lifting: L(n+1) ≥ 2^C(n,k)·L(n), and a sharper second-order bound for odd n

Plain-language reading of `two_pow_choose_mul_L_le n k hk2`: for every n and every k ≥ 2, the number of T1 closure
systems on n + 1 points is at least 2^C(n,k) times the number on n points. The construction: add a new point p; the
members without p are the sets of size < k together with any family A of k-sets (a down-set); the members with p are
G + p for a T1 system G on the old points. (Checked against the known values: L(4) = 545 ≥ 2^3·8, L(7) ≥ 2^20·L(6).)
`two_pow_lift_mid_le_L n hn`: for n ≥ 4, L(n+1) ≥ 2^(2·C(n,⌊n/2⌋) + ⌊C(n,⌊n/2⌋)/(n+2)⌋). For odd N = n + 1 = 2r + 1,
`choose_mid_odd` gives (2r+1)·C(2r,r) = (r+1)·C(2r+1,r), i.e. 2·C(n,n/2) = m(N)·(1 + 1/N) and C(n,n/2)/(n+2) = m(N)/(2N),
so log₂ L(N) ≥ m(N)(1 + 3/(2N)) − 1, against m(N)(1 + 1/(N+2)) − 1 from Corollary S.1. -/

section lifting

/-- A subset of `Fin n` viewed in `Fin (n+1)`, without the new point `Fin.last n`. -/
def lift0 {n : ℕ} (Y : Finset (Fin n)) : Finset (Fin (n + 1)) := Y.map Fin.castSuccEmb

/-- A subset of `Fin n` viewed in `Fin (n+1)`, with the new point `Fin.last n` added. -/
def lift1 {n : ℕ} (Y : Finset (Fin n)) : Finset (Fin (n + 1)) := insert (Fin.last n) (lift0 Y)

lemma last_not_mem_lift0 {n : ℕ} (Y : Finset (Fin n)) : Fin.last n ∉ lift0 Y := by
  simp [lift0]

lemma last_mem_lift1 {n : ℕ} (Y : Finset (Fin n)) : Fin.last n ∈ lift1 Y := mem_insert_self _ _

lemma lift0_injective {n : ℕ} : Function.Injective (lift0 (n := n)) := Finset.map_injective _

lemma lift1_injective {n : ℕ} : Function.Injective (lift1 (n := n)) := by
  intro Y Y' h
  apply lift0_injective
  have h' := congrArg (fun S => S.erase (Fin.last n)) h
  simp only [lift1, Finset.erase_insert (last_not_mem_lift0 _)] at h'
  exact h'

lemma lift0_ne_lift1 {n : ℕ} (Y Z : Finset (Fin n)) : lift0 Y ≠ lift1 Z := fun h =>
  last_not_mem_lift0 Y (h ▸ last_mem_lift1 Z)

lemma lift0_inter {n : ℕ} (Y Y' : Finset (Fin n)) : lift0 Y ∩ lift0 Y' = lift0 (Y ∩ Y') :=
  (Finset.map_inter Y Y').symm

lemma lift0_inter_lift1 {n : ℕ} (Y Z : Finset (Fin n)) : lift0 Y ∩ lift1 Z = lift0 (Y ∩ Z) := by
  rw [lift1, Finset.inter_insert_of_notMem (last_not_mem_lift0 Y), lift0_inter]

lemma lift1_inter {n : ℕ} (Z Z' : Finset (Fin n)) : lift1 Z ∩ lift1 Z' = lift1 (Z ∩ Z') := by
  rw [lift1, lift1, lift1, ← Finset.insert_inter_distrib, lift0_inter]

lemma lift1_univ {n : ℕ} : lift1 (univ : Finset (Fin n)) = univ := by
  ext x
  simp only [lift1, lift0, mem_insert, mem_map, mem_univ, true_and, Fin.coe_castSuccEmb, iff_true]
  rcases Fin.eq_castSucc_or_eq_last x with ⟨i, rfl⟩ | rfl
  · exact Or.inr ⟨i, rfl⟩
  · exact Or.inl rfl

/-- The lifted family: sets of size < k and members of `A`, without the new point; members of `G`, with it. -/
def liftFam {n : ℕ} (k : ℕ) (A G : Finset (Finset (Fin n))) : Finset (Finset (Fin (n + 1))) :=
  ((univ.filter (fun Y : Finset (Fin n) => Y.card < k)) ∪ A).image lift0 ∪ G.image lift1

lemma mem_liftFam {n k : ℕ} {A G : Finset (Finset (Fin n))} {X : Finset (Fin (n + 1))} :
    X ∈ liftFam k A G ↔ (∃ Y, (Y.card < k ∨ Y ∈ A) ∧ lift0 Y = X) ∨ (∃ Z ∈ G, lift1 Z = X) := by
  simp only [liftFam, mem_union, mem_image, mem_filter, mem_univ, true_and]

lemma down_mem {n k : ℕ} {A : Finset (Finset (Fin n))} (hA : ∀ Y ∈ A, Y.card = k) {Y W : Finset (Fin n)}
    (hY : Y.card < k ∨ Y ∈ A) (hW : W ⊆ Y) : W.card < k ∨ W ∈ A := by
  rcases hY with h | h
  · exact Or.inl (lt_of_le_of_lt (card_le_card hW) h)
  · by_cases hc : W.card < k
    · exact Or.inl hc
    · right
      have : W = Y := eq_of_subset_of_card_le hW (by rw [hA Y h]; omega)
      rw [this]; exact h

lemma isT1_liftFam {n k : ℕ} (hk2 : 2 ≤ k) {A G : Finset (Finset (Fin n))} (hA : ∀ Y ∈ A, Y.card = k)
    (hG : IsT1 G) : IsT1 (liftFam k A G) := by
  obtain ⟨hGi, hGu, hGe, -⟩ := hG
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X hX X' hX'
    rw [mem_liftFam] at hX hX' ⊢
    rcases hX with ⟨Y, hY, rfl⟩ | ⟨Z, hZ, rfl⟩ <;> rcases hX' with ⟨Y', hY', rfl⟩ | ⟨Z', hZ', rfl⟩
    · exact Or.inl ⟨Y ∩ Y', down_mem hA hY inter_subset_left, (lift0_inter Y Y').symm⟩
    · exact Or.inl ⟨Y ∩ Z', down_mem hA hY inter_subset_left, (lift0_inter_lift1 Y Z').symm⟩
    · exact Or.inl ⟨Y' ∩ Z, down_mem hA hY' inter_subset_left,
        by rw [inter_comm (lift1 Z) (lift0 Y'), lift0_inter_lift1]⟩
    · exact Or.inr ⟨Z ∩ Z', hGi Z hZ Z' hZ', (lift1_inter Z Z').symm⟩
  · rw [mem_liftFam]; exact Or.inr ⟨univ, hGu, lift1_univ⟩
  · rw [mem_liftFam]; exact Or.inl ⟨∅, Or.inl (by rw [card_empty]; omega), by simp [lift0]⟩
  · intro x
    rw [mem_liftFam]
    rcases Fin.eq_castSucc_or_eq_last x with ⟨i, rfl⟩ | rfl
    · exact Or.inl ⟨{i}, Or.inl (by rw [card_singleton]; omega), by simp [lift0]⟩
    · exact Or.inr ⟨∅, hGe, by simp [lift1, lift0]⟩

lemma liftFam_sub {n k : ℕ} {A G A' G' : Finset (Finset (Fin n))} (hA : ∀ Y ∈ A, Y.card = k)
    (h : liftFam k A G = liftFam k A' G') : A ⊆ A' ∧ G ⊆ G' := by
  constructor
  · intro Y hY
    have hm : lift0 Y ∈ liftFam k A G := mem_liftFam.2 (Or.inl ⟨Y, Or.inr hY, rfl⟩)
    rw [h, mem_liftFam] at hm
    rcases hm with ⟨Y', hY', he⟩ | ⟨Z, -, he⟩
    · rw [lift0_injective he] at hY'
      rcases hY' with h' | h'
      · have := hA Y hY; omega
      · exact h'
    · exact absurd he.symm (lift0_ne_lift1 Y Z)
  · intro Z hZ
    have hm : lift1 Z ∈ liftFam k A G := mem_liftFam.2 (Or.inr ⟨Z, hZ, rfl⟩)
    rw [h, mem_liftFam] at hm
    rcases hm with ⟨Y, -, he⟩ | ⟨Z', hZ', he⟩
    · exact absurd he (lift0_ne_lift1 Y Z)
    · rwa [lift1_injective he] at hZ'

/-- **Lifting.** L(n+1) ≥ 2^C(n,k)·L(n) for every k ≥ 2. -/
theorem two_pow_choose_mul_L_le (n k : ℕ) (hk2 : 2 ≤ k) : 2 ^ n.choose k * L n ≤ L (n + 1) := by
  classical
  set S := (powersetCard k (univ : Finset (Fin n))).powerset ×ˢ T1Fam (Fin n) with hS
  have hcard : S.card = 2 ^ n.choose k * L n := by
    rw [hS, card_product, card_powerset, card_powersetCard, card_univ, Fintype.card_fin, L]
  rw [← hcard, L]
  refine card_le_card_of_injOn (fun p => liftFam k p.1 p.2) ?_ ?_
  · intro p hp
    have hp' : p ∈ S := hp
    rw [hS, mem_product, mem_powerset] at hp'
    have hA : ∀ Y ∈ p.1, Y.card = k := fun Y hY => (mem_powersetCard.1 (hp'.1 hY)).2
    have hG : IsT1 p.2 := by simpa [T1Fam] using hp'.2
    simp only [T1Fam, mem_coe, mem_filter, mem_univ, true_and]
    exact isT1_liftFam hk2 hA hG
  · intro p hp q hq hpq
    have hp' : p ∈ S := hp
    have hq' : q ∈ S := hq
    rw [hS, mem_product, mem_powerset] at hp' hq'
    have hAp : ∀ Y ∈ p.1, Y.card = k := fun Y hY => (mem_powersetCard.1 (hp'.1 hY)).2
    have hAq : ∀ Y ∈ q.1, Y.card = k := fun Y hY => (mem_powersetCard.1 (hq'.1 hY)).2
    have e : liftFam k p.1 p.2 = liftFam k q.1 q.2 := hpq
    obtain ⟨h1, h2⟩ := liftFam_sub hAp e
    obtain ⟨h3, h4⟩ := liftFam_sub hAq e.symm
    exact Prod.ext (Subset.antisymm h1 h3) (Subset.antisymm h2 h4)

/-- Lifting combined with Corollary S.1: for n ≥ 4, L(n+1) ≥ 2^(2·C(n,⌊n/2⌋) + ⌊C(n,⌊n/2⌋)/(n+2)⌋). -/
theorem two_pow_lift_mid_le_L (n : ℕ) (hn : 4 ≤ n) :
    2 ^ (2 * n.choose (n / 2) + n.choose (n / 2) / (n + 2)) ≤ L (n + 1) := by
  have h1 := two_pow_choose_mul_L_le n (n / 2) (by omega)
  have h2 := two_pow_mid_add_le_L n hn
  calc 2 ^ (2 * n.choose (n / 2) + n.choose (n / 2) / (n + 2))
      = 2 ^ n.choose (n / 2) * 2 ^ (n.choose (n / 2) + n.choose (n / 2) / (n + 2)) := by
        rw [← pow_add]; congr 1; ring
    _ ≤ 2 ^ n.choose (n / 2) * L n := Nat.mul_le_mul_left _ h2
    _ ≤ L (n + 1) := h1

/-- The middle binomial coefficients at an odd size: (2r+1)·C(2r,r) = (r+1)·C(2r+1,r). -/
lemma choose_mid_odd (r : ℕ) : (2 * r + 1) * (2 * r).choose r = (r + 1) * (2 * r + 1).choose r := by
  rw [Nat.add_one_mul_choose_eq, Nat.choose_symm_half]; ring

/-- The odd case in the middle-binomial normalization: for r ≥ 2, with N = 2r + 1 and m = C(N,⌊N/2⌋),
L(N) ≥ 2^(2·C(2r,r) + ⌊C(2r,r)/(2r+2)⌋), where 2·C(2r,r)·N = m·(N+1) (`choose_mid_odd`). -/
theorem two_pow_odd_le_L (r : ℕ) (hr : 2 ≤ r) :
    2 ^ (2 * (2 * r).choose r + (2 * r).choose r / (2 * r + 2)) ≤ L (2 * r + 1) ∧
      2 * (2 * r).choose r * (2 * r + 1) = (2 * r + 1).choose ((2 * r + 1) / 2) * (2 * r + 2) := by
  refine ⟨?_, ?_⟩
  · have h := two_pow_lift_mid_le_L (2 * r) (by omega)
    rwa [show 2 * r / 2 = r by omega] at h
  · rw [show (2 * r + 1) / 2 = r by omega]
    have := choose_mid_odd r
    nlinarith [this]

end lifting


/-! ## Theorem C, lower bound: many T1 systems miss a given set

Plain-language reading of `two_pow_le_card_missing k r X c`: let X be a set of size k ≥ 2 on a finite ground set of
size n, c a point outside X, and 2 ≤ r < n. Then at least 2^(C(n,r) − C(n−k−1, r−k)) T1 closure systems do not contain
X (natural-number subtraction; when r < k the subtracted term is C(·,0) = 1 and the bound is weaker than the truth).
Construction (`missFam`): with T = X ∪ {c}, take [n], all sets of size < r whose trace on T is not X, and any family A
of r-sets whose trace on T is not X. Two traces P, P' ≠ X inside T cannot meet in X: X ⊆ P ⊆ T and P ≠ X force c ∈ P.
With r = ⌊n/2⌋ and fixed k the exponent is (1 − 2^(−(k+1)) − o(1))·m(n), which matches the upper bound of Theorem C
(`card_missing_le`) to first order in the exponent. -/

section thmClower
variable {α : Type*} [DecidableEq α] [Fintype α]

/-- [univ], the sets of size < r with trace on T different from X, and the family A. -/
def missFam (r : ℕ) (T X : Finset α) (A : Finset (Finset α)) : Finset (Finset α) :=
  univ.filter (fun Y : Finset α => Y.card < r ∧ ¬ (Y ∩ T = X)) ∪ A ∪ {univ}

lemma mem_missFam {r : ℕ} {T X : Finset α} {A : Finset (Finset α)} {Y : Finset α} :
    Y ∈ missFam r T X A ↔ (Y.card < r ∧ ¬ (Y ∩ T = X)) ∨ Y ∈ A ∨ Y = univ := by
  simp only [missFam, mem_union, mem_filter, mem_univ, true_and, mem_singleton, or_assoc]

lemma trace_inter_ne {T X P P' : Finset α} {c : α} (hT : T = insert c X) (hcX : c ∉ X)
    (hP : ¬ (P ∩ T = X)) (hP' : ¬ (P' ∩ T = X)) : ¬ ((P ∩ P') ∩ T = X) := by
  intro h
  have hXP : X ⊆ P ∩ T := by
    intro x hx
    rw [← h] at hx
    simp only [mem_inter] at hx ⊢
    exact ⟨hx.1.1, hx.2⟩
  have hXP' : X ⊆ P' ∩ T := by
    intro x hx
    rw [← h] at hx
    simp only [mem_inter] at hx ⊢
    exact ⟨hx.1.2, hx.2⟩
  have key : ∀ Q : Finset α, X ⊆ Q ∩ T → ¬ (Q ∩ T = X) → c ∈ Q := by
    intro Q hXQ hQ
    by_contra hc
    apply hQ
    apply Subset.antisymm _ hXQ
    intro x hx
    rw [mem_inter, hT, mem_insert] at hx
    rcases hx.2 with h' | h'
    · rw [h'] at hx; exact absurd hx.1 hc
    · exact h'
  have hcP := key P hXP hP
  have hcP' := key P' hXP' hP'
  apply hcX
  rw [← h, mem_inter, mem_inter, hT]
  exact ⟨⟨hcP, hcP'⟩, mem_insert_self _ _⟩

lemma isT1_missFam {r : ℕ} {T X : Finset α} {c : α} (hT : T = insert c X) (hcX : c ∉ X) (hk : 2 ≤ X.card)
    (hr : 2 ≤ r) {A : Finset (Finset α)} (hA : ∀ Y ∈ A, Y.card = r ∧ ¬ (Y ∩ T = X)) :
    IsT1 (missFam r T X A) := by
  -- every member has trace ≠ X
  have huT : ¬ ((univ : Finset α) ∩ T = X) := by
    intro h
    rw [univ_inter, hT] at h
    apply hcX
    rw [← h]
    exact mem_insert_self _ _
  have htr : ∀ Y ∈ missFam r T X A, ¬ (Y ∩ T = X) := by
    intro Y hY
    rw [mem_missFam] at hY
    rcases hY with h | h | h
    · exact h.2
    · exact (hA Y h).2
    · rw [h]; exact huT
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Y hY Y' hY'
    by_cases hu : Y = univ
    · rw [hu, univ_inter]; rw [hu] at hY; exact hY'
    by_cases hu' : Y' = univ
    · rw [hu', inter_univ]; exact hY
    have hYr : Y.card ≤ r := by
      rw [mem_missFam] at hY
      rcases hY with h | h | h
      · exact h.1.le
      · exact (hA Y h).1.le
      · exact absurd h hu
    by_cases hc : (Y ∩ Y').card < r
    · rw [mem_missFam]
      exact Or.inl ⟨hc, trace_inter_ne hT hcX (htr Y hY) (htr Y' hY')⟩
    · have hle : Y.card ≤ (Y ∩ Y').card := by omega
      have hEq : Y ∩ Y' = Y := eq_of_subset_of_card_le inter_subset_left hle
      rw [hEq]; exact hY
  · rw [mem_missFam]; exact Or.inr (Or.inr rfl)
  · rw [mem_missFam]
    refine Or.inl ⟨by rw [card_empty]; omega, ?_⟩
    intro h
    rw [empty_inter] at h
    rw [← h, card_empty] at hk
    omega
  · intro i
    rw [mem_missFam]
    refine Or.inl ⟨by rw [card_singleton]; omega, ?_⟩
    intro h
    have hsub : ({i} : Finset α) ∩ T ⊆ {i} := inter_subset_left
    have hc := card_le_card hsub
    rw [h, card_singleton] at hc
    omega

lemma not_mem_missFam {r : ℕ} {T X : Finset α} {c : α} (hT : T = insert c X) (hcX : c ∉ X)
    {A : Finset (Finset α)} (hA : ∀ Y ∈ A, Y.card = r ∧ ¬ (Y ∩ T = X)) : X ∉ missFam r T X A := by
  have hXT : X ∩ T = X := by
    rw [hT]
    exact inter_eq_left.2 (subset_insert _ _)
  rw [mem_missFam]
  rintro (h | h | h)
  · exact h.2 hXT
  · exact (hA X h).2 hXT
  · apply hcX
    rw [h]
    exact mem_univ _

lemma missFam_recover {r : ℕ} (hrn : r < Fintype.card α) {T X : Finset α} {A : Finset (Finset α)}
    (hA : ∀ Y ∈ A, Y.card = r ∧ ¬ (Y ∩ T = X)) : (missFam r T X A).filter (fun Y => Y.card = r) = A := by
  ext Y
  rw [mem_filter, mem_missFam]
  constructor
  · rintro ⟨h | h | h, hc⟩
    · omega
    · exact h
    · rw [h, card_univ] at hc; omega
  · intro h
    exact ⟨Or.inr (Or.inl h), (hA Y h).1⟩

/-- **Theorem C, lower bound (finite form).** -/
theorem two_pow_le_card_missing (k r : ℕ) (X : Finset α) (c : α) (hcX : c ∉ X) (hXk : X.card = k)
    (hk : 2 ≤ k) (hr : 2 ≤ r) (hrn : r < Fintype.card α) :
    2 ^ ((Fintype.card α).choose r - (Fintype.card α - (k + 1)).choose (r - k)) ≤
      ((T1Fam α).filter (fun F => X ∉ F)).card := by
  classical
  set T : Finset α := insert c X with hT
  set R := (powersetCard r (univ : Finset α)).filter (fun Y => ¬ (Y ∩ T = X)) with hRdef
  have hbad : ((powersetCard r (univ : Finset α)).filter (fun Y => Y ∩ T = X)).card ≤
      (Fintype.card α - (k + 1)).choose (r - k) := by
    calc _ ≤ (powersetCard (r - k) (univ \ T)).card := by
          refine card_le_card_of_injOn (fun Y => Y \ X) ?_ ?_
          · intro Y hY
            have hY' : Y ∈ (powersetCard r (univ : Finset α)).filter (fun Y => Y ∩ T = X) := hY
            rw [mem_filter, mem_powersetCard] at hY'
            obtain ⟨⟨-, hYc⟩, htr⟩ := hY'
            have hXY : X ⊆ Y := by rw [← htr]; exact inter_subset_left
            simp only [mem_coe, mem_powersetCard]
            refine ⟨?_, ?_⟩
            · intro y hy
              rw [mem_sdiff] at hy ⊢
              refine ⟨mem_univ _, fun hyT => hy.2 ?_⟩
              rw [← htr]
              exact mem_inter.2 ⟨hy.1, hyT⟩
            · rw [card_sdiff_of_subset hXY, hYc, hXk]
          · intro Y hY Y' hY' h
            have hY1 : Y ∈ (powersetCard r (univ : Finset α)).filter (fun Y => Y ∩ T = X) := hY
            have hY2 : Y' ∈ (powersetCard r (univ : Finset α)).filter (fun Y => Y ∩ T = X) := hY'
            rw [mem_filter] at hY1 hY2
            have hXY : X ⊆ Y := by rw [← hY1.2]; exact inter_subset_left
            have hXY' : X ⊆ Y' := by rw [← hY2.2]; exact inter_subset_left
            have h' : Y \ X = Y' \ X := h
            calc Y = Y \ X ∪ X := (sdiff_union_of_subset hXY).symm
              _ = Y' \ X ∪ X := by rw [h']
              _ = Y' := sdiff_union_of_subset hXY'
      _ = (Fintype.card α - (k + 1)).choose (r - k) := by
          rw [card_powersetCard, card_sdiff_of_subset (subset_univ _), card_univ, hT,
            card_insert_of_notMem hcX, hXk]
  have hR : (Fintype.card α).choose r - (Fintype.card α - (k + 1)).choose (r - k) ≤ R.card := by
    have hsplit := card_filter_add_card_filter_not (s := powersetCard r (univ : Finset α))
      (fun Y => Y ∩ T = X)
    rw [card_powersetCard, card_univ] at hsplit
    rw [hRdef]
    omega
  have hAof : ∀ A ∈ R.powerset, ∀ Y ∈ A, Y.card = r ∧ ¬ (Y ∩ T = X) := by
    intro A hA Y hY
    have h1 := mem_powerset.1 hA hY
    rw [hRdef, mem_filter, mem_powersetCard] at h1
    exact ⟨h1.1.2, h1.2⟩
  calc 2 ^ ((Fintype.card α).choose r - (Fintype.card α - (k + 1)).choose (r - k)) ≤ 2 ^ R.card :=
        Nat.pow_le_pow_right (by norm_num) hR
    _ = R.powerset.card := (card_powerset R).symm
    _ ≤ _ := by
        refine card_le_card_of_injOn (fun A => missFam r T X A) ?_ ?_
        · intro A hA
          have hA' : A ∈ R.powerset := hA
          simp only [mem_coe, mem_filter, T1Fam, mem_univ, true_and]
          exact ⟨isT1_missFam hT hcX (by omega) hr (hAof A hA'), not_mem_missFam hT hcX (hAof A hA')⟩
        · intro A hA B hB h
          have h' : missFam r T X A = missFam r T X B := h
          rw [← missFam_recover hrn (hAof A hA), ← missFam_recover hrn (hAof B hB), h']

end thmClower


end Davis
