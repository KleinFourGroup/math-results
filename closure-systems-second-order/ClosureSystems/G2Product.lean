import ClosureSystems.T1Closure.Basic

/-! # Theorem G, Steps 1–3: N(n) ≤ |G₂(n)| ≤ 2·Π_{j<n} Z(n, j)

Formalization of results/g2_count.md, Steps 1–3 (the level recursion and the factorization), added 2026-11-15.
The proof here replaces the Harris inequality by an injection, which suffices because one of the two functions is the
indicator of the up-set {F : F ⊇ H}.

Plain-language reading. `α` is a finite ground set with n = |α| elements; L_j is the set of j-subsets.
* `hubsAt j D`    : the j-sets contained in at least two members of D (for D ⊆ L_{j+1}: the j-sets with two upper
                    covers in D); its size is c_j(D).
* `IsG2Trunc m F` : every member of F has size ≤ m, and for every j < m, each j-set with at least two upper covers
                    (members of size j + 1 containing it) in F belongs to F. For m = n this is Alekseev's class G₂
                    ("every set with ≥ 2 upper covers in F is in F"; sets of size n have no upper covers).
* `G2Trunc m`     : the families with `IsG2Trunc m`.
* `Zlev j`        : Σ_{D ⊆ L_{j+1}} 2^{C(n,j) − c_j(D)}, i.e. 2^{C(n,j)}·Z(n, j) with Z(n, j) = Σ_D 2^{−c_j(D)}.
Main theorems (axioms checked at the end):
* `card_G2Trunc_le` : |G2Trunc m|·2^{Σ_{j<m} C(n,j)} ≤ 2·Π_{j<m} Zlev j for every m.
* `interClosed_mem_G2` : every ∩-closed family lies in `G2Trunc n` (N(n) ≤ |G₂(n)|).
* `relax_bound`, `u1_codes` (Propositions U1(i)/U3, precise form, end of file): see the section header there.
* `g2_lower` (Theorem G, lower bound, end of file): 2^{K + Σ_{j>⌊n/2⌋} ⌈C(n,j)/n⌉} ≤ |G₂(n)| for n ≥ 1.
* `N_mul_le_prod` : N(n)·2^{2ⁿ − 1} ≤ 2·Π_{j<n} Zlev j, i.e. N(n) ≤ |G₂(n)| ≤ 2·Π_{j=0}^{n−1} Z(n, j), which is
  log₂N(n) ≤ 1 + Σ_{j=0}^{n−1} f(n, j) with f(n, j) = log₂ Z(n, j) (results/g2_count.md, end of Step 3).
-/

open Finset

namespace G2Product

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- `j`-sets contained in at least two members of `D`. -/
def hubsAt (j : ℕ) (D : Finset (Finset α)) : Finset (Finset α) :=
  (powersetCard j (univ : Finset α)).filter (fun A => 2 ≤ (D.filter (fun B => A ⊆ B)).card)

/-- Truncated G₂ condition up to level `m`. -/
def IsG2Trunc (m : ℕ) (F : Finset (Finset α)) : Prop :=
  (∀ X ∈ F, X.card ≤ m) ∧ ∀ j < m, hubsAt j (F.filter (fun B => B.card = j + 1)) ⊆ F

instance (m : ℕ) (F : Finset (Finset α)) : Decidable (IsG2Trunc m F) := by
  unfold IsG2Trunc; infer_instance

variable (α) in
/-- Families satisfying the truncated G₂ condition up to level `m`. -/
def G2Trunc (m : ℕ) : Finset (Finset (Finset α)) := univ.filter (IsG2Trunc m)

variable (α) in
/-- 2^{C(n,j)}·Z(n,j) = Σ_{D ⊆ L_{j+1}} 2^{C(n,j) − c_j(D)}. -/
def Zlev (j : ℕ) : ℕ :=
  ∑ D ∈ (powersetCard (j + 1) (univ : Finset α)).powerset,
    2 ^ ((Fintype.card α).choose j - (hubsAt j D).card)

lemma hubsAt_mono (j : ℕ) {D D' : Finset (Finset α)} (h : D ⊆ D') : hubsAt j D ⊆ hubsAt j D' := by
  intro A hA
  rw [hubsAt, mem_filter] at hA ⊢
  exact ⟨hA.1, le_trans hA.2 (card_le_card (filter_subset_filter _ h))⟩

lemma card_of_mem_hubsAt {j : ℕ} {D : Finset (Finset α)} {A : Finset α} (hA : A ∈ hubsAt j D) : A.card = j :=
  (mem_powersetCard.1 (mem_filter.1 hA).1).2

lemma card_hubsAt_le (j : ℕ) (D : Finset (Finset α)) : (hubsAt j D).card ≤ (Fintype.card α).choose j := by
  calc (hubsAt j D).card ≤ (powersetCard j (univ : Finset α)).card := card_le_card (filter_subset _ _)
    _ = (Fintype.card α).choose j := by rw [card_powersetCard, card_univ]

lemma card_G2Trunc_zero : (G2Trunc α 0).card = 2 := by
  have h : G2Trunc α 0 = ({∅} : Finset (Finset α)).powerset := by
    ext F
    simp only [G2Trunc, IsG2Trunc, mem_filter, mem_univ, true_and, mem_powerset, Nat.not_lt_zero,
      IsEmpty.forall_iff, implies_true, and_true, Nat.le_zero, card_eq_zero]
    constructor
    · intro h X hX
      rw [mem_singleton]
      exact h X hX
    · intro h X hX
      exact mem_singleton.1 (h hX)
  rw [h, card_powerset, card_singleton, pow_one]

/-- Removing top-level sets keeps the truncated G₂ condition (W_m is decreasing). -/
lemma sdiff_mem_G2Trunc {m : ℕ} {F T : Finset (Finset α)} (hF : F ∈ G2Trunc α m)
    (hT : ∀ X ∈ T, X.card = m) : F \ T ∈ G2Trunc α m := by
  rw [G2Trunc, mem_filter] at hF ⊢
  obtain ⟨-, hcard, hhub⟩ := hF
  refine ⟨mem_univ _, fun X hX => hcard X (mem_sdiff.1 hX).1, fun j hj => ?_⟩
  intro A hA
  have hA' : A ∈ hubsAt j (F.filter (fun B => B.card = j + 1)) :=
    hubsAt_mono j (filter_subset_filter _ sdiff_subset) hA
  refine mem_sdiff.2 ⟨hhub j hj hA', fun hAT => ?_⟩
  have h1 := hT A hAT
  have h2 := card_of_mem_hubsAt hA
  omega

/-- The factorization step: for H ⊆ L_m, 2^{|H|}·#{F ∈ G2Trunc m : H ⊆ F} ≤ |G2Trunc m|. -/
lemma pow_mul_card_filter_le {m : ℕ} {H : Finset (Finset α)} (hH : ∀ X ∈ H, X.card = m) :
    2 ^ H.card * ((G2Trunc α m).filter (fun F => H ⊆ F)).card ≤ (G2Trunc α m).card := by
  set S := (G2Trunc α m).filter (fun F => H ⊆ F) with hS
  have hprod : (S ×ˢ H.powerset).card = 2 ^ H.card * S.card := by
    rw [card_product, card_powerset, mul_comm]
  rw [← hprod]
  apply card_le_card_of_injOn (fun p => p.1 \ p.2)
  · intro p hp
    rw [mem_coe, mem_product] at hp
    have hp1 := hp.1
    rw [hS, mem_filter] at hp1
    exact sdiff_mem_G2Trunc hp1.1 (fun X hX => hH X (mem_powerset.1 hp.2 hX))
  · intro p hp q hq hpq
    rw [mem_coe, mem_product, hS, mem_filter, mem_powerset] at hp hq
    simp only at hpq
    have hHp : H ⊆ p.1 := hp.1.2
    have hHq : H ⊆ q.1 := hq.1.2
    have hTp : p.2 = H \ (p.1 \ p.2) := by
      ext z
      simp only [mem_sdiff, not_and, not_not]
      constructor
      · intro hz
        exact ⟨hp.2 hz, fun _ => hz⟩
      · rintro ⟨hzH, hz⟩
        exact hz (hHp hzH)
    have hTq : q.2 = H \ (q.1 \ q.2) := by
      ext z
      simp only [mem_sdiff, not_and, not_not]
      constructor
      · intro hz
        exact ⟨hq.2 hz, fun _ => hz⟩
      · rintro ⟨hzH, hz⟩
        exact hz (hHq hzH)
    have h2 : p.2 = q.2 := by rw [hTp, hTq, hpq]
    have h1 : p.1 = q.1 := by
      rw [← sdiff_union_of_subset (hp.2.trans hHp), ← sdiff_union_of_subset (hq.2.trans hHq), hpq, h2]
    exact Prod.ext h1 h2

/-- The level recursion: |G2Trunc (m+1)|·2^{C(n,m)} ≤ |G2Trunc m|·Zlev m. -/
lemma card_G2Trunc_succ_le (m : ℕ) :
    (G2Trunc α (m + 1)).card * 2 ^ (Fintype.card α).choose m ≤ (G2Trunc α m).card * Zlev α m := by
  set Lm1 := powersetCard (m + 1) (univ : Finset α) with hLm1
  set S := (Lm1.powerset ×ˢ G2Trunc α m).filter (fun p => hubsAt m p.1 ⊆ p.2) with hS
  -- Step 1: G2Trunc (m+1) injects into S
  have hinj : (G2Trunc α (m + 1)).card ≤ S.card := by
    apply card_le_card_of_injOn (fun F => (F.filter (fun B => B.card = m + 1), F.filter (fun B => B.card ≤ m)))
    · intro F hF
      rw [mem_coe, G2Trunc, mem_filter] at hF
      obtain ⟨-, hcard, hhub⟩ := hF
      rw [mem_coe, hS, mem_filter, mem_product, mem_powerset]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro X hX
        rw [mem_filter] at hX
        exact mem_powersetCard.2 ⟨subset_univ _, hX.2⟩
      · rw [G2Trunc, mem_filter]
        refine ⟨mem_univ _, fun X hX => (mem_filter.1 hX).2, fun j hj => ?_⟩
        have hfilt : (F.filter (fun B => B.card ≤ m)).filter (fun B => B.card = j + 1) =
            F.filter (fun B => B.card = j + 1) := by
          ext B
          simp only [mem_filter]
          constructor
          · rintro ⟨⟨hB, -⟩, hBc⟩
            exact ⟨hB, hBc⟩
          · rintro ⟨hB, hBc⟩
            exact ⟨⟨hB, by omega⟩, hBc⟩
        rw [hfilt]
        intro A hA
        exact mem_filter.2 ⟨hhub j (by omega) hA, by rw [card_of_mem_hubsAt hA]; omega⟩
      · intro A hA
        exact mem_filter.2 ⟨hhub m (by omega) hA, by rw [card_of_mem_hubsAt hA]⟩
    · intro F hF G hG hFG
      rw [mem_coe, G2Trunc, mem_filter] at hF hG
      simp only [Prod.mk.injEq] at hFG
      have hsplit : ∀ K : Finset (Finset α), (∀ X ∈ K, X.card ≤ m + 1) →
          K = K.filter (fun B => B.card = m + 1) ∪ K.filter (fun B => B.card ≤ m) := by
        intro K hK
        ext B
        simp only [mem_union, mem_filter]
        constructor
        · intro hB
          have := hK B hB
          by_cases hc : B.card = m + 1
          · exact Or.inl ⟨hB, hc⟩
          · exact Or.inr ⟨hB, by omega⟩
        · rintro (⟨hB, -⟩ | ⟨hB, -⟩) <;> exact hB
      rw [hsplit F hF.2.1, hsplit G hG.2.1, hFG.1, hFG.2]
  -- Step 2: |S|·2^{C(n,m)} ≤ |G2Trunc m|·Zlev m
  have hScard : S.card = ∑ D ∈ Lm1.powerset, ((G2Trunc α m).filter (fun F => hubsAt m D ⊆ F)).card := by
    rw [hS, card_filter, sum_product]
    refine sum_congr rfl (fun D _ => ?_)
    rw [card_filter]
  have hterm : ∀ D ∈ Lm1.powerset,
      ((G2Trunc α m).filter (fun F => hubsAt m D ⊆ F)).card * 2 ^ (Fintype.card α).choose m ≤
        (G2Trunc α m).card * 2 ^ ((Fintype.card α).choose m - (hubsAt m D).card) := by
    intro D _
    have hk := pow_mul_card_filter_le (m := m) (H := hubsAt m D) (fun X hX => card_of_mem_hubsAt hX)
    have hc := card_hubsAt_le m D
    have hpow : 2 ^ (Fintype.card α).choose m =
        2 ^ (hubsAt m D).card * 2 ^ ((Fintype.card α).choose m - (hubsAt m D).card) := by
      rw [← pow_add, Nat.add_sub_cancel' hc]
    rw [hpow, ← mul_assoc, mul_comm _ (2 ^ (hubsAt m D).card)]
    exact Nat.mul_le_mul_right _ hk
  calc (G2Trunc α (m + 1)).card * 2 ^ (Fintype.card α).choose m
      ≤ S.card * 2 ^ (Fintype.card α).choose m := Nat.mul_le_mul_right _ hinj
    _ = ∑ D ∈ Lm1.powerset, ((G2Trunc α m).filter (fun F => hubsAt m D ⊆ F)).card *
          2 ^ (Fintype.card α).choose m := by rw [hScard, sum_mul]
    _ ≤ ∑ D ∈ Lm1.powerset, (G2Trunc α m).card *
          2 ^ ((Fintype.card α).choose m - (hubsAt m D).card) := sum_le_sum hterm
    _ = (G2Trunc α m).card * Zlev α m := by rw [Zlev, mul_sum]

/-- |G2Trunc m|·2^{Σ_{j<m} C(n,j)} ≤ 2·Π_{j<m} Zlev j. -/
theorem card_G2Trunc_le (m : ℕ) :
    (G2Trunc α m).card * 2 ^ (∑ j ∈ range m, (Fintype.card α).choose j) ≤
      2 * ∏ j ∈ range m, Zlev α j := by
  induction m with
  | zero => simp [card_G2Trunc_zero]
  | succ m ih =>
    rw [sum_range_succ, prod_range_succ, pow_add]
    calc (G2Trunc α (m + 1)).card * (2 ^ (∑ j ∈ range m, (Fintype.card α).choose j) *
          2 ^ (Fintype.card α).choose m)
        = ((G2Trunc α (m + 1)).card * 2 ^ (Fintype.card α).choose m) *
            2 ^ (∑ j ∈ range m, (Fintype.card α).choose j) := by ring
      _ ≤ ((G2Trunc α m).card * Zlev α m) * 2 ^ (∑ j ∈ range m, (Fintype.card α).choose j) :=
          Nat.mul_le_mul_right _ (card_G2Trunc_succ_le m)
      _ = ((G2Trunc α m).card * 2 ^ (∑ j ∈ range m, (Fintype.card α).choose j)) * Zlev α m := by ring
      _ ≤ (2 * ∏ j ∈ range m, Zlev α j) * Zlev α m := Nat.mul_le_mul_right _ ih
      _ = 2 * ((∏ j ∈ range m, Zlev α j) * Zlev α m) := by ring

/-- Every ∩-closed family is in G₂: two distinct upper covers B, B' of A meet exactly in A. -/
theorem interClosed_mem_G2 (F : Finset (Finset α)) (hF : Davis.InterClosed F) :
    F ∈ G2Trunc α (Fintype.card α) := by
  rw [G2Trunc, mem_filter]
  refine ⟨mem_univ _, fun X _ => card_le_univ X, fun j _ => ?_⟩
  intro A hA
  rw [hubsAt, mem_filter, mem_powersetCard] at hA
  obtain ⟨⟨-, hAc⟩, h2⟩ := hA
  obtain ⟨B, hB, B', hB', hne⟩ := one_lt_card.1 (by omega : 1 < ((F.filter (fun B => B.card = j + 1)).filter
    (fun B => A ⊆ B)).card)
  rw [mem_filter, mem_filter] at hB hB'
  obtain ⟨⟨hBF, hBc⟩, hAB⟩ := hB
  obtain ⟨⟨hB'F, hB'c⟩, hAB'⟩ := hB'
  have hI : B ∩ B' ∈ F := hF B hBF B' hB'F
  have hsub : A ⊆ B ∩ B' := subset_inter hAB hAB'
  have hle : (B ∩ B').card ≤ j := by
    by_contra hgt
    rw [not_le] at hgt
    have e1 : B ∩ B' = B := eq_of_subset_of_card_le inter_subset_left (by omega)
    have e2 : B ∩ B' = B' := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact hne (e1.symm.trans e2)
  have hEq : A = B ∩ B' := eq_of_subset_of_card_le hsub (by omega)
  rw [hEq]
  exact hI

/-- **Theorem G, Steps 1–3.** N(n)·2^{2ⁿ − 1} ≤ 2·Π_{j<n} Zlev j; equivalently N(n) ≤ |G₂(n)| ≤ 2·Π_{j<n} Z(n, j). -/
theorem N_mul_le_prod (n : ℕ) :
    Davis.N n * 2 ^ (2 ^ n - 1) ≤ 2 * ∏ j ∈ range n, Zlev (Fin n) j := by
  have hsum : ∑ j ∈ range n, n.choose j = 2 ^ n - 1 := by
    have h := Nat.sum_range_choose n
    rw [sum_range_succ, Nat.choose_self] at h
    omega
  have hsub : Davis.ICFam (Fin n) ⊆ G2Trunc (Fin n) n := by
    intro F hF
    have hF' : Davis.InterClosed F := (mem_filter.1 hF).2
    have := interClosed_mem_G2 F hF'
    rwa [Fintype.card_fin] at this
  have h := card_G2Trunc_le (α := Fin n) n
  rw [Fintype.card_fin, hsum] at h
  calc Davis.N n * 2 ^ (2 ^ n - 1) ≤ (G2Trunc (Fin n) n).card * 2 ^ (2 ^ n - 1) :=
        Nat.mul_le_mul_right _ (card_le_card hsub)
    _ ≤ 2 * ∏ j ∈ range n, Zlev (Fin n) j := h

/-! ## Theorem R (reduction to the upper half), upper bound

Plain-language reading (results/t1_reduction.md, Lemma 0 and Theorem R). Fix `m` and put `k = m + 1 ≥ 1`.
* `NK α k`          : the number of ∩-closed families containing every set of size < k (N^{(k)}(n)).
* `UpperClosed k U` : X ∩ Y ∈ U whenever X, Y ∈ U and |X ∩ Y| > k.
* `forced k U`      : the sets X ∩ Y of size exactly k with X, Y ∈ U (Forced_k(U)).
* `upperFams α k`   : the upper-closed families of sets of size > k.
* `pairFams α k`    : the pairs (U, D) with U ∈ `upperFams α k`, D ⊆ L_k and Forced_k(U) ⊆ D.
* `theoremR_upper`  : N(n)·2^{Σ_{i<k} C(n,i)}·2^{C(n,k)} ≤ 2·Π_{i<k} Zlev i · N^{(k)}(n), i.e.
    N(n) ≤ 2·Π_{i<k} Z(n,i) · 2^{−C(n,k)} · N^{(k)}(n).
  For k = ⌊n/2⌋ the factor 2·Π_{i<k} Z(n,i)·2^{−K} is 2^{E(n)}, since Σ_{i<k} g(n,i) = K − 1, so this is Theorem R's
  upper bound N(n) ≤ 2^{E(n)}·N^{(k)}(n). It holds for every k ≥ 1, not only at the middle.
* `NK_le_N` : the lower bound N^{(k)}(n) ≤ N(n).
* `lemma0` : N^{(k)}(n) = Σ_{U upper-closed} 2^{C(n,k) − |Forced_k(U)|}, i.e. N^{(k)} = 2^{C(n,k)}·Ω(n) (Lemma 0).
-/

variable (α) in
/-- N^{(k)}: ∩-closed families containing every set of size < k. -/
def NK (k : ℕ) : ℕ := ((Davis.ICFam α).filter (fun F => ∀ A : Finset α, A.card < k → A ∈ F)).card

/-- X ∩ Y ∈ U whenever X, Y ∈ U and |X ∩ Y| > k. -/
def UpperClosed (k : ℕ) (U : Finset (Finset α)) : Prop :=
  ∀ X ∈ U, ∀ Y ∈ U, k < (X ∩ Y).card → X ∩ Y ∈ U

instance (k : ℕ) (U : Finset (Finset α)) : Decidable (UpperClosed k U) := by
  unfold UpperClosed; infer_instance

/-- Forced_k(U): intersections of two members of U that have size exactly k. -/
def forced (k : ℕ) (U : Finset (Finset α)) : Finset (Finset α) :=
  ((U ×ˢ U).image (fun p => p.1 ∩ p.2)).filter (fun Z => Z.card = k)

variable (α) in
def upperFams (k : ℕ) : Finset (Finset (Finset α)) :=
  (univ : Finset (Finset (Finset α))).filter (fun U => (∀ X ∈ U, k < X.card) ∧ UpperClosed k U)

variable (α) in
def pairFams (k : ℕ) : Finset (Finset (Finset α) × Finset (Finset α)) :=
  (upperFams α k ×ˢ (powersetCard k (univ : Finset α)).powerset).filter (fun q => forced k q.1 ⊆ q.2)

lemma NK_le_N (k : ℕ) : NK α k ≤ (Davis.ICFam α).card := card_le_card (filter_subset _ _)

/-- In a ∩-closed family, every j-set with two upper covers in F lies in F. -/
lemma hubsAt_subset_of_interClosed {F : Finset (Finset α)} (hF : Davis.InterClosed F) (j : ℕ) :
    hubsAt j (F.filter (fun B => B.card = j + 1)) ⊆ F := by
  intro A hA
  rw [hubsAt, mem_filter, mem_powersetCard] at hA
  obtain ⟨⟨-, hAc⟩, h2⟩ := hA
  obtain ⟨B, hB, B', hB', hne⟩ := one_lt_card.1 (by omega : 1 < ((F.filter (fun B => B.card = j + 1)).filter
    (fun B => A ⊆ B)).card)
  rw [mem_filter, mem_filter] at hB hB'
  obtain ⟨⟨hBF, hBc⟩, hAB⟩ := hB
  obtain ⟨⟨hB'F, hB'c⟩, hAB'⟩ := hB'
  have hle : (B ∩ B').card ≤ j := by
    by_contra hgt
    rw [not_le] at hgt
    have e1 : B ∩ B' = B := eq_of_subset_of_card_le inter_subset_left (by omega)
    have e2 : B ∩ B' = B' := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact hne (e1.symm.trans e2)
  have hEq : A = B ∩ B' := eq_of_subset_of_card_le (subset_inter hAB hAB') (by omega)
  rw [hEq]
  exact hF B hBF B' hB'F

omit [Fintype α] in
lemma card_filter_superset_powerset' (s t : Finset (Finset α)) (hts : t ⊆ s) :
    (s.powerset.filter (fun A => t ⊆ A)).card = 2 ^ (s.card - t.card) := by
  have h : s.powerset.filter (fun A => t ⊆ A) = (s \ t).powerset.image (fun B => B ∪ t) := by
    ext A
    simp only [mem_filter, mem_powerset, mem_image]
    constructor
    · rintro ⟨hAs, htA⟩
      exact ⟨A \ t, sdiff_subset_sdiff hAs le_rfl, sdiff_union_of_subset htA⟩
    · rintro ⟨B, hB, rfl⟩
      exact ⟨union_subset (hB.trans sdiff_subset) hts, subset_union_right⟩
  rw [h, card_image_of_injOn, card_powerset, card_sdiff_of_subset hts]
  intro B1 hB1 B2 hB2 hEq
  have hd1 : Disjoint B1 t := by
    have := mem_powerset.1 (mem_coe.1 hB1); exact disjoint_of_subset_left this sdiff_disjoint
  have hd2 : Disjoint B2 t := by
    have := mem_powerset.1 (mem_coe.1 hB2); exact disjoint_of_subset_left this sdiff_disjoint
  have hEq' : B1 ∪ t = B2 ∪ t := hEq
  calc B1 = (B1 ∪ t) \ t := (union_sdiff_cancel_right hd1).symm
    _ = (B2 ∪ t) \ t := by rw [hEq']
    _ = B2 := union_sdiff_cancel_right hd2

/-- #{P ∈ G2Trunc m : hubs_m(D) ⊆ P}·2^{C(n,m)} ≤ |G2Trunc m|·2^{C(n,m) − c_m(D)}. -/
lemma card_filter_hubs_mul_le (m : ℕ) (D : Finset (Finset α)) :
    ((G2Trunc α m).filter (fun F => hubsAt m D ⊆ F)).card * 2 ^ (Fintype.card α).choose m ≤
      (G2Trunc α m).card * 2 ^ ((Fintype.card α).choose m - (hubsAt m D).card) := by
  have hk := pow_mul_card_filter_le (m := m) (H := hubsAt m D) (fun X hX => card_of_mem_hubsAt hX)
  have hc := card_hubsAt_le m D
  have hpow : 2 ^ (Fintype.card α).choose m =
      2 ^ (hubsAt m D).card * 2 ^ ((Fintype.card α).choose m - (hubsAt m D).card) := by
    rw [← pow_add, Nat.add_sub_cancel' hc]
  rw [hpow, ← mul_assoc, mul_comm _ (2 ^ (hubsAt m D).card)]
  exact Nat.mul_le_mul_right _ hk

/-- Harris at level m + 1 for a principal up-set: 2^{|H|}·Σ_{D ⊇ H} 2^{C(n,m) − c_m(D)} ≤ Zlev m. -/
lemma pow_mul_sum_superset_le (m : ℕ) (H : Finset (Finset α)) :
    2 ^ H.card * ∑ D ∈ (powersetCard (m + 1) (univ : Finset α)).powerset.filter (fun D => H ⊆ D),
        2 ^ ((Fintype.card α).choose m - (hubsAt m D).card) ≤ Zlev α m := by
  set Lk := powersetCard (m + 1) (univ : Finset α) with hLk
  set w : Finset (Finset α) → ℕ := fun D => 2 ^ ((Fintype.card α).choose m - (hubsAt m D).card) with hw
  set Sd := Lk.powerset.filter (fun D => H ⊆ D) with hSd
  set S := Sd ×ˢ H.powerset with hS
  have h1 : 2 ^ H.card * ∑ D ∈ Sd, w D = ∑ p ∈ S, w p.1 := by
    rw [hS, sum_product, mul_sum]
    refine sum_congr rfl (fun D _ => ?_)
    simp only [sum_const, card_powerset, smul_eq_mul]
  have h2 : ∑ p ∈ S, w p.1 ≤ ∑ p ∈ S, w (p.1 \ p.2) := by
    refine sum_le_sum (fun p _ => ?_)
    simp only [hw]
    exact Nat.pow_le_pow_right (by norm_num)
      (Nat.sub_le_sub_left (card_le_card (hubsAt_mono m sdiff_subset)) _)
  have hinj : Set.InjOn (fun p : Finset (Finset α) × Finset (Finset α) => p.1 \ p.2) S := by
    intro p hp q hq hpq
    simp only [mem_coe, hS, mem_product, hSd, mem_filter, mem_powerset] at hp hq
    simp only at hpq
    have hHp : H ⊆ p.1 := hp.1.2
    have hHq : H ⊆ q.1 := hq.1.2
    have hTp : p.2 = H \ (p.1 \ p.2) := by
      ext z
      simp only [mem_sdiff, not_and, not_not]
      constructor
      · intro hz
        exact ⟨hp.2 hz, fun _ => hz⟩
      · rintro ⟨hzH, hz⟩
        exact hz (hHp hzH)
    have hTq : q.2 = H \ (q.1 \ q.2) := by
      ext z
      simp only [mem_sdiff, not_and, not_not]
      constructor
      · intro hz
        exact ⟨hq.2 hz, fun _ => hz⟩
      · rintro ⟨hzH, hz⟩
        exact hz (hHq hzH)
    have e2 : p.2 = q.2 := by rw [hTp, hTq, hpq]
    have e1 : p.1 = q.1 := by
      rw [← sdiff_union_of_subset (hp.2.trans hHp), ← sdiff_union_of_subset (hq.2.trans hHq), hpq, e2]
    exact Prod.ext e1 e2
  have h3 : ∑ p ∈ S, w (p.1 \ p.2) = ∑ D ∈ S.image (fun p => p.1 \ p.2), w D := (sum_image hinj).symm
  have h4 : S.image (fun p => p.1 \ p.2) ⊆ Lk.powerset := by
    intro D hD
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hD
    rw [hS, mem_product, hSd, mem_filter, mem_powerset] at hp
    exact mem_powerset.2 (sdiff_subset.trans hp.1.1)
  calc 2 ^ H.card * ∑ D ∈ Sd, w D = ∑ p ∈ S, w p.1 := h1
    _ ≤ ∑ p ∈ S, w (p.1 \ p.2) := h2
    _ = ∑ D ∈ S.image (fun p => p.1 \ p.2), w D := h3
    _ ≤ ∑ D ∈ Lk.powerset, w D := sum_le_sum_of_subset h4
    _ = Zlev α m := rfl

/-- Per upper part: (Σ_{D ⊇ H} 2^{C(n,m) − c_m(D)})·2^{C(n,m+1)} ≤ Zlev m · #{D ⊆ L_{m+1} : D ⊇ H}. -/
lemma sum_superset_mul_le (m : ℕ) {H : Finset (Finset α)}
    (hH : H ⊆ powersetCard (m + 1) (univ : Finset α)) :
    (∑ D ∈ (powersetCard (m + 1) (univ : Finset α)).powerset.filter (fun D => H ⊆ D),
        2 ^ ((Fintype.card α).choose m - (hubsAt m D).card)) * 2 ^ (Fintype.card α).choose (m + 1) ≤
      Zlev α m * ((powersetCard (m + 1) (univ : Finset α)).powerset.filter (fun D => H ⊆ D)).card := by
  have hcard := card_filter_superset_powerset' (powersetCard (m + 1) (univ : Finset α)) H hH
  rw [card_powersetCard, card_univ] at hcard
  have hHle : H.card ≤ (Fintype.card α).choose (m + 1) := by
    have := card_le_card hH
    rwa [card_powersetCard, card_univ] at this
  have hk := pow_mul_sum_superset_le m H
  rw [hcard]
  have hpow : 2 ^ (Fintype.card α).choose (m + 1) =
      2 ^ H.card * 2 ^ ((Fintype.card α).choose (m + 1) - H.card) := by
    rw [← pow_add, Nat.add_sub_cancel' hHle]
  rw [hpow, ← mul_assoc, mul_comm _ (2 ^ H.card)]
  exact Nat.mul_le_mul_right _ hk

/-- Lemma 0, the direction needed: (U, D) ↦ L_{<k} ∪ D ∪ U is an injection into the families counted by N^{(k)}. -/
lemma card_pairFams_le (m : ℕ) : (pairFams α (m + 1)).card ≤ NK α (m + 1) := by
  rw [NK]
  apply card_le_card_of_injOn
    (fun q => ((univ : Finset (Finset α)).filter (fun A => A.card < m + 1)) ∪ q.2 ∪ q.1)
  · intro q hq
    rw [mem_coe, pairFams, mem_filter, mem_product, upperFams, mem_filter, mem_powerset] at hq
    obtain ⟨⟨⟨-, hUc, hUcl⟩, hD⟩, hFD⟩ := hq
    have hDc : ∀ X ∈ q.2, X.card = m + 1 := fun X hX => (mem_powersetCard.1 (hD hX)).2
    rw [mem_coe, mem_filter, Davis.ICFam, mem_filter]
    refine ⟨⟨mem_univ _, ?_⟩, fun A hA => ?_⟩
    · intro X hX Y hY
      by_cases hZ : (X ∩ Y).card < m + 1
      · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨mem_univ _, hZ⟩))
      · rw [not_lt] at hZ
        have hXc : m + 1 ≤ X.card := le_trans hZ (card_le_card inter_subset_left)
        have hYc : m + 1 ≤ Y.card := le_trans hZ (card_le_card inter_subset_right)
        have hX' : X ∈ q.2 ∨ X ∈ q.1 := by
          rcases mem_union.1 hX with hX | hX
          · rcases mem_union.1 hX with hX | hX
            · have := (mem_filter.1 hX).2; omega
            · exact Or.inl hX
          · exact Or.inr hX
        have hY' : Y ∈ q.2 ∨ Y ∈ q.1 := by
          rcases mem_union.1 hY with hY | hY
          · rcases mem_union.1 hY with hY | hY
            · have := (mem_filter.1 hY).2; omega
            · exact Or.inl hY
          · exact Or.inr hY
        rcases hX' with hXD | hXU
        · have e : X ∩ Y = X := eq_of_subset_of_card_le inter_subset_left (by rw [hDc X hXD]; exact hZ)
          rw [e]; exact hX
        · rcases hY' with hYD | hYU
          · have e : X ∩ Y = Y := eq_of_subset_of_card_le inter_subset_right (by rw [hDc Y hYD]; exact hZ)
            rw [e]; exact hY
          · by_cases hZk : (X ∩ Y).card = m + 1
            · have : X ∩ Y ∈ forced (m + 1) q.1 :=
                mem_filter.2 ⟨mem_image.2 ⟨(X, Y), mem_product.2 ⟨hXU, hYU⟩, rfl⟩, hZk⟩
              exact mem_union_left _ (mem_union_right _ (hFD this))
            · exact mem_union_right _ (hUcl X hXU Y hYU (by omega))
    · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨mem_univ _, hA⟩))
  · intro q hq r hr hqr
    rw [mem_coe, pairFams, mem_filter, mem_product, upperFams, mem_filter, mem_powerset] at hq hr
    simp only at hqr
    have hqD : ∀ X ∈ q.2, X.card = m + 1 := fun X hX => (mem_powersetCard.1 (hq.1.2 hX)).2
    have hrD : ∀ X ∈ r.2, X.card = m + 1 := fun X hX => (mem_powersetCard.1 (hr.1.2 hX)).2
    have hqU := hq.1.1.2.1
    have hrU := hr.1.1.2.1
    have recD : ∀ (D U : Finset (Finset α)), (∀ X ∈ D, X.card = m + 1) → (∀ X ∈ U, m + 1 < X.card) →
        (((univ : Finset (Finset α)).filter (fun A => A.card < m + 1)) ∪ D ∪ U).filter
          (fun B => B.card = m + 1) = D := by
      intro D U hD hU
      ext B
      simp only [mem_filter, mem_union, mem_univ, true_and]
      constructor
      · rintro ⟨(h | h) | h, hc⟩
        · omega
        · exact h
        · have := hU B h; omega
      · intro h
        exact ⟨Or.inl (Or.inr h), hD B h⟩
    have recU : ∀ (D U : Finset (Finset α)), (∀ X ∈ D, X.card = m + 1) → (∀ X ∈ U, m + 1 < X.card) →
        (((univ : Finset (Finset α)).filter (fun A => A.card < m + 1)) ∪ D ∪ U).filter
          (fun B => m + 1 < B.card) = U := by
      intro D U hD hU
      ext B
      simp only [mem_filter, mem_union, mem_univ, true_and]
      constructor
      · rintro ⟨(h | h) | h, hc⟩
        · omega
        · have := hD B h; omega
        · exact h
      · intro h
        exact ⟨Or.inr h, hU B h⟩
    have e2 : q.2 = r.2 := by rw [← recD q.2 q.1 hqD hqU, hqr, recD r.2 r.1 hrD hrU]
    have e1 : q.1 = r.1 := by rw [← recU q.2 q.1 hqD hqU, hqr, recU r.2 r.1 hrD hrU]
    exact Prod.ext e1 e2

/-- **Theorem R, upper bound** (integer form, every k = m + 1 ≥ 1):
N(n)·2^{Σ_{i<k} C(n,i)}·2^{C(n,k)} ≤ 2·Π_{i<k} Zlev i · N^{(k)}(n). -/
theorem theoremR_upper (m : ℕ) :
    (Davis.ICFam α).card * 2 ^ (∑ i ∈ range (m + 1), (Fintype.card α).choose i) *
        2 ^ (Fintype.card α).choose (m + 1) ≤
      2 * (∏ i ∈ range (m + 1), Zlev α i) * NK α (m + 1) := by
  set G := G2Trunc α m with hG
  set Lk := powersetCard (m + 1) (univ : Finset α) with hLk
  set PF := pairFams α (m + 1) with hPF
  set w : Finset (Finset α) → ℕ := fun D => 2 ^ ((Fintype.card α).choose m - (hubsAt m D).card) with hw
  set T := (G ×ˢ PF).filter (fun r => hubsAt m r.2.2 ⊆ r.1) with hT
  -- R1: ∩-closed families inject into T
  have hR1 : (Davis.ICFam α).card ≤ T.card := by
    apply card_le_card_of_injOn (fun F => (F.filter (fun B => B.card ≤ m),
      (F.filter (fun B => m + 1 < B.card), F.filter (fun B => B.card = m + 1))))
    · intro F hF
      rw [mem_coe, Davis.ICFam, mem_filter] at hF
      have hIC := hF.2
      rw [mem_coe, hT, mem_filter, mem_product]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [hG, G2Trunc, mem_filter]
        refine ⟨mem_univ _, fun X hX => (mem_filter.1 hX).2, fun j hj => ?_⟩
        have hfilt : (F.filter (fun B => B.card ≤ m)).filter (fun B => B.card = j + 1) =
            F.filter (fun B => B.card = j + 1) := by
          ext B
          simp only [mem_filter]
          constructor
          · rintro ⟨⟨hB, -⟩, hBc⟩
            exact ⟨hB, hBc⟩
          · rintro ⟨hB, hBc⟩
            exact ⟨⟨hB, by omega⟩, hBc⟩
        rw [hfilt]
        intro A hA
        exact mem_filter.2 ⟨hubsAt_subset_of_interClosed hIC j hA, by rw [card_of_mem_hubsAt hA]; omega⟩
      · rw [hPF, pairFams, mem_filter, mem_product, upperFams, mem_filter, mem_powerset]
        refine ⟨⟨⟨mem_univ _, fun X hX => (mem_filter.1 hX).2, ?_⟩, ?_⟩, ?_⟩
        · intro X hX Y hY hXY
          exact mem_filter.2 ⟨hIC X (mem_filter.1 hX).1 Y (mem_filter.1 hY).1, hXY⟩
        · intro X hX
          exact mem_powersetCard.2 ⟨subset_univ _, (mem_filter.1 hX).2⟩
        · intro Z hZ
          rw [forced, mem_filter, mem_image] at hZ
          obtain ⟨⟨p, hp, rfl⟩, hZc⟩ := hZ
          rw [mem_product] at hp
          exact mem_filter.2 ⟨hIC p.1 (mem_filter.1 hp.1).1 p.2 (mem_filter.1 hp.2).1, hZc⟩
      · intro A hA
        exact mem_filter.2 ⟨hubsAt_subset_of_interClosed hIC m hA, by rw [card_of_mem_hubsAt hA]⟩
    · intro F _ F' _ hFF
      simp only [Prod.mk.injEq] at hFF
      obtain ⟨h1, h2, h3⟩ := hFF
      have hsplit : ∀ K : Finset (Finset α), K = K.filter (fun B => B.card ≤ m) ∪
          (K.filter (fun B => m + 1 < B.card) ∪ K.filter (fun B => B.card = m + 1)) := by
        intro K
        ext B
        simp only [mem_union, mem_filter]
        constructor
        · intro hB
          by_cases h1 : B.card ≤ m
          · exact Or.inl ⟨hB, h1⟩
          · by_cases h2 : B.card = m + 1
            · exact Or.inr (Or.inr ⟨hB, h2⟩)
            · exact Or.inr (Or.inl ⟨hB, by omega⟩)
        · rintro (⟨hB, -⟩ | ⟨hB, -⟩ | ⟨hB, -⟩) <;> exact hB
      rw [hsplit F, hsplit F', h1, h2, h3]
  -- R2: |T|·2^{C(n,m)} ≤ |G|·Σ_q w(q.2)
  have hTcard : T.card = ∑ q ∈ PF, (G.filter (fun P => hubsAt m q.2 ⊆ P)).card := by
    rw [hT, card_filter, sum_product, sum_comm]
    refine sum_congr rfl (fun q _ => ?_)
    rw [card_filter]
  have hR2 : T.card * 2 ^ (Fintype.card α).choose m ≤ G.card * ∑ q ∈ PF, w q.2 := by
    rw [hTcard, sum_mul, mul_sum]
    exact sum_le_sum (fun q _ => card_filter_hubs_mul_le m q.2)
  -- R3: (Σ_q w(q.2))·2^{C(n,m+1)} ≤ Zlev m · |PF|
  have hsumPF : ∑ q ∈ PF, w q.2 = ∑ U ∈ upperFams α (m + 1),
      ∑ D ∈ Lk.powerset.filter (fun D => forced (m + 1) U ⊆ D), w D := by
    rw [hPF, pairFams, sum_filter, sum_product]
    refine sum_congr rfl (fun U _ => ?_)
    rw [sum_filter]
  have hcardPF : PF.card = ∑ U ∈ upperFams α (m + 1),
      (Lk.powerset.filter (fun D => forced (m + 1) U ⊆ D)).card := by
    rw [hPF, pairFams, card_filter, sum_product]
    refine sum_congr rfl (fun U _ => ?_)
    rw [card_filter]
  have hR3 : (∑ q ∈ PF, w q.2) * 2 ^ (Fintype.card α).choose (m + 1) ≤ Zlev α m * PF.card := by
    rw [hsumPF, hcardPF, sum_mul, mul_sum]
    refine sum_le_sum (fun U _ => ?_)
    have hH : forced (m + 1) U ⊆ Lk := by
      intro Z hZ
      exact mem_powersetCard.2 ⟨subset_univ _, (mem_filter.1 hZ).2⟩
    exact sum_superset_mul_le m hH
  -- R4 and the G₂ product below level m
  have hR4 := card_pairFams_le (α := α) m
  have hG2 := card_G2Trunc_le (α := α) m
  rw [sum_range_succ, prod_range_succ, pow_add]
  set N0 := (Davis.ICFam α).card
  set Sm := ∑ i ∈ range m, (Fintype.card α).choose i
  set W := ∑ q ∈ PF, w q.2
  calc N0 * (2 ^ Sm * 2 ^ (Fintype.card α).choose m) * 2 ^ (Fintype.card α).choose (m + 1)
      = (N0 * 2 ^ (Fintype.card α).choose m) * 2 ^ Sm * 2 ^ (Fintype.card α).choose (m + 1) := by ring
    _ ≤ (T.card * 2 ^ (Fintype.card α).choose m) * 2 ^ Sm * 2 ^ (Fintype.card α).choose (m + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hR1))
    _ ≤ (G.card * W) * 2 ^ Sm * 2 ^ (Fintype.card α).choose (m + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hR2)
    _ = (G.card * 2 ^ Sm) * (W * 2 ^ (Fintype.card α).choose (m + 1)) := by ring
    _ ≤ (2 * ∏ i ∈ range m, Zlev α i) * (Zlev α m * PF.card) := Nat.mul_le_mul hG2 hR3
    _ ≤ (2 * ∏ i ∈ range m, Zlev α i) * (Zlev α m * NK α (m + 1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hR4)
    _ = 2 * ((∏ i ∈ range m, Zlev α i) * Zlev α m) * NK α (m + 1) := by ring


/-- |pairFams| = Σ_U 2^{C(n,k) − |Forced_k(U)|} = 2^{C(n,k)}·Ω(n) (for k = m + 1). -/
lemma card_pairFams_eq (m : ℕ) : (pairFams α (m + 1)).card =
    ∑ U ∈ upperFams α (m + 1), 2 ^ ((Fintype.card α).choose (m + 1) - (forced (m + 1) U).card) := by
  rw [pairFams, card_filter, sum_product]
  refine sum_congr rfl (fun U _ => ?_)
  rw [← card_filter]
  have hH : forced (m + 1) U ⊆ powersetCard (m + 1) (univ : Finset α) := by
    intro Z hZ
    exact mem_powersetCard.2 ⟨subset_univ _, (mem_filter.1 hZ).2⟩
  rw [card_filter_superset_powerset' _ _ hH, card_powersetCard, card_univ]

/-- Lemma 0, the other direction: F ↦ (F_{>k}, F_k) injects the families counted by N^{(k)} into `pairFams`. -/
lemma NK_le_card_pairFams (m : ℕ) : NK α (m + 1) ≤ (pairFams α (m + 1)).card := by
  rw [NK]
  apply card_le_card_of_injOn (fun F => (F.filter (fun B => m + 1 < B.card), F.filter (fun B => B.card = m + 1)))
  · intro F hF
    rw [mem_coe, mem_filter, Davis.ICFam, mem_filter] at hF
    have hIC := hF.1.2
    rw [mem_coe, pairFams, mem_filter, mem_product, upperFams, mem_filter, mem_powerset]
    refine ⟨⟨⟨mem_univ _, fun X hX => (mem_filter.1 hX).2, ?_⟩, ?_⟩, ?_⟩
    · intro X hX Y hY hXY
      exact mem_filter.2 ⟨hIC X (mem_filter.1 hX).1 Y (mem_filter.1 hY).1, hXY⟩
    · intro X hX
      exact mem_powersetCard.2 ⟨subset_univ _, (mem_filter.1 hX).2⟩
    · intro Z hZ
      rw [forced, mem_filter, mem_image] at hZ
      obtain ⟨⟨p, hp, rfl⟩, hZc⟩ := hZ
      rw [mem_product] at hp
      exact mem_filter.2 ⟨hIC p.1 (mem_filter.1 hp.1).1 p.2 (mem_filter.1 hp.2).1, hZc⟩
  · intro F hF F' hF' hFF
    rw [mem_coe, mem_filter] at hF hF'
    simp only [Prod.mk.injEq] at hFF
    have hsplit : ∀ K : Finset (Finset α), (∀ A : Finset α, A.card < m + 1 → A ∈ K) →
        K = (univ : Finset (Finset α)).filter (fun A => A.card < m + 1) ∪
          (K.filter (fun B => m + 1 < B.card) ∪ K.filter (fun B => B.card = m + 1)) := by
      intro K hK
      ext B
      simp only [mem_union, mem_filter, mem_univ, true_and]
      constructor
      · intro hB
        by_cases h1 : B.card < m + 1
        · exact Or.inl h1
        · by_cases h2 : B.card = m + 1
          · exact Or.inr (Or.inr ⟨hB, h2⟩)
          · exact Or.inr (Or.inl ⟨hB, by omega⟩)
      · rintro (h | ⟨hB, -⟩ | ⟨hB, -⟩)
        · exact hK B h
        · exact hB
        · exact hB
    rw [hsplit F hF.2, hsplit F' hF'.2, hFF.1, hFF.2]

/-- **Lemma 0** (integer form): N^{(k)}(n) = Σ_{U upper-closed} 2^{C(n,k) − |Forced_k(U)|} = 2^{C(n,k)}·Ω(n),
for k = m + 1. -/
theorem lemma0 (m : ℕ) : NK α (m + 1) =
    ∑ U ∈ upperFams α (m + 1), 2 ^ ((Fintype.card α).choose (m + 1) - (forced (m + 1) U).card) := by
  rw [← card_pairFams_eq]
  exact le_antisymm (NK_le_card_pairFams m) (card_pairFams_le m)


/-! ## Theorem G, lower bound: K + Σ_{j>⌊n/2⌋} ⌈C(n,j)/n⌉ ≤ log₂|G₂(n)|

Plain-language reading. On Fin n, `gsSum X` is the sum of the elements of X modulo n (Graham–Sloane). Two distinct
sets of the same size j + 1 with the same `gsSum` share at most j − 1 elements (`gs_code`), so no j-set has two upper
covers among them. Taking every set below the middle level k = ⌊n/2⌋, an arbitrary family of k-sets, and an arbitrary
subfamily of one Graham–Sloane class at each level j > k (a class with ≥ ⌈C(n,j)/n⌉ members exists by pigeonhole) gives
members of G₂(n). Hence `g2_lower`: 2^{K + Σ_{j ∈ (k, n]} ⌈C(n,j)/n⌉} ≤ |G₂(n)|, with ⌈C/n⌉ written (C + n − 1)/n.
-/

/-- Sum of the elements modulo n (Graham–Sloane residue). -/
def gsSum {n : ℕ} (X : Finset (Fin n)) : ℕ := (∑ x ∈ X, (x : ℕ)) % n

/-- Graham–Sloane: distinct (j+1)-sets with the same residue share fewer than j elements. -/
lemma gs_code {n j : ℕ} {X Y : Finset (Fin n)} (hX : X.card = j + 1) (hY : Y.card = j + 1)
    (hs : gsSum X = gsSum Y) (hne : X ≠ Y) : (X ∩ Y).card < j := by
  by_contra hge
  rw [not_lt] at hge
  have hXY : (X ∩ Y).card ≤ j + 1 := by rw [← hX]; exact card_le_card inter_subset_left
  have hlt : (X ∩ Y).card < j + 1 := by
    by_contra h
    have h1 : X ∩ Y = X := eq_of_subset_of_card_le inter_subset_left (by omega)
    have h2 : X ∩ Y = Y := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact hne (h1.symm.trans h2)
  have hc : (X ∩ Y).card = j := by omega
  have hXd : (X \ Y).card = 1 := by
    have := card_sdiff_add_card_inter X Y
    omega
  have hYd : (Y \ X).card = 1 := by
    have := card_sdiff_add_card_inter Y X
    rw [inter_comm] at this
    omega
  obtain ⟨a, ha⟩ := card_eq_one.1 hXd
  obtain ⟨b, hb⟩ := card_eq_one.1 hYd
  have hsX : ∑ x ∈ X, (x : ℕ) = ∑ x ∈ X ∩ Y, (x : ℕ) + a := by
    rw [← sum_inter_add_sum_sdiff X Y, ha, sum_singleton]
  have hsY : ∑ x ∈ Y, (x : ℕ) = ∑ x ∈ X ∩ Y, (x : ℕ) + b := by
    rw [← sum_inter_add_sum_sdiff Y X, hb, sum_singleton, inter_comm]
  have haY : a ∉ Y := by
    have : a ∈ X \ Y := by rw [ha]; exact mem_singleton_self a
    exact (mem_sdiff.1 this).2
  have hbY : b ∈ Y := by
    have : b ∈ Y \ X := by rw [hb]; exact mem_singleton_self b
    exact (mem_sdiff.1 this).1
  have hab : a ≠ b := fun h => haY (h ▸ hbY)
  unfold gsSum at hs
  rw [hsX, hsY] at hs
  have hmod : (a : ℕ) % n = (b : ℕ) % n := Nat.ModEq.add_left_cancel' _ hs
  rw [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at hmod
  exact hab (Fin.ext hmod)

/-- Pigeonhole: some residue class of j-sets has at least C(n,j)/n members. -/
lemma exists_big_class (n j : ℕ) (hn : 1 ≤ n) : ∃ r : ℕ,
    n.choose j ≤ n * ((powersetCard j (univ : Finset (Fin n))).filter (fun X => gsSum X = r)).card := by
  by_contra h
  push Not at h
  set s := powersetCard j (univ : Finset (Fin n))
  have hmaps : ∀ X ∈ s, gsSum X ∈ range n := fun X _ => mem_range.2 (Nat.mod_lt _ (by omega))
  have hfib := card_eq_sum_card_fiberwise hmaps
  have hs : s.card = n.choose j := by rw [card_powersetCard, card_univ, Fintype.card_fin]
  have hlt : ∑ r ∈ range n, n * (s.filter (fun X => gsSum X = r)).card < ∑ r ∈ range n, n.choose j :=
    sum_lt_sum_of_nonempty (nonempty_range_iff.2 (by omega)) (fun r _ => h r)
  rw [← mul_sum, ← hfib, hs, sum_const, card_range, smul_eq_mul] at hlt
  exact lt_irrefl _ hlt

/-- **Theorem G, lower bound.** 2^{C(n,⌊n/2⌋) + Σ_{⌊n/2⌋ < j ≤ n} ⌈C(n,j)/n⌉} ≤ |G₂(n)|. -/
theorem g2_lower (n : ℕ) (hn : 1 ≤ n) :
    2 ^ (n.choose (n / 2) + ∑ j ∈ Ioc (n / 2) n, (n.choose j + n - 1) / n) ≤ (G2Trunc (Fin n) n).card := by
  set k := n / 2 with hk
  choose r hr using fun j => exists_big_class n j hn
  set Cj : ℕ → Finset (Finset (Fin n)) :=
    fun j => (powersetCard j (univ : Finset (Fin n))).filter (fun X => gsSum X = r j) with hCj
  set C := (Ioc k n).biUnion Cj with hC
  have hCjc : ∀ j, ∀ X ∈ Cj j, X.card = j := fun j X hX => (mem_powersetCard.1 (mem_filter.1 hX).1).2
  have hCdisj : ((Ioc k n : Finset ℕ) : Set ℕ).PairwiseDisjoint Cj := by
    intro a _ b _ hab
    simp only [Function.onFun]
    rw [disjoint_left]
    intro X hXa hXb
    exact hab ((hCjc a X hXa).symm.trans (hCjc b X hXb))
  have hCcard : (n.choose k + ∑ j ∈ Ioc k n, (n.choose j + n - 1) / n) ≤ n.choose k + C.card := by
    rw [hC, card_biUnion hCdisj]
    have : ∀ j ∈ Ioc k n, (n.choose j + n - 1) / n ≤ (Cj j).card := by
      intro j _
      have h : n.choose j ≤ n * (Cj j).card := hr j
      have hlt : (n.choose j + n - 1) / n < (Cj j).card + 1 := by
        rw [Nat.div_lt_iff_lt_mul (by omega), add_mul, one_mul, mul_comm (Cj j).card n]
        omega
      omega
    have := sum_le_sum this
    omega
  set low := (univ : Finset (Finset (Fin n))).filter (fun A => A.card < k) with hlow
  set Lk := powersetCard k (univ : Finset (Fin n)) with hLk
  have hdom : (Lk.powerset ×ˢ C.powerset).card = 2 ^ (n.choose k + C.card) := by
    rw [card_product, card_powerset, card_powerset, hLk, card_powersetCard, card_univ, Fintype.card_fin, pow_add]
  have hCmem : ∀ X ∈ C, k < X.card ∧ X ∈ Cj X.card := by
    intro X hX
    obtain ⟨j, hj, hXj⟩ := mem_biUnion.1 hX
    have := hCjc j X hXj
    subst this
    exact ⟨(mem_Ioc.1 hj).1, hXj⟩
  calc 2 ^ (n.choose k + ∑ j ∈ Ioc k n, (n.choose j + n - 1) / n)
      ≤ 2 ^ (n.choose k + C.card) := Nat.pow_le_pow_right (by norm_num) hCcard
    _ = (Lk.powerset ×ˢ C.powerset).card := hdom.symm
    _ ≤ (G2Trunc (Fin n) n).card := by
      apply card_le_card_of_injOn (fun p => low ∪ p.1 ∪ p.2)
      · intro p hp
        rw [mem_coe, mem_product, mem_powerset, mem_powerset] at hp
        obtain ⟨hA, hD⟩ := hp
        rw [mem_coe, G2Trunc, mem_filter]
        refine ⟨mem_univ _, fun X _ => by simpa using card_le_univ X, fun j hj => ?_⟩
        intro Z hZ
        dsimp only at hZ ⊢
        have hZc := card_of_mem_hubsAt hZ
        by_cases hjk : j < k
        · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨mem_univ _, by omega⟩))
        · exfalso
          rw [hubsAt, mem_filter] at hZ
          obtain ⟨X, hX, Y, hY, hne⟩ := one_lt_card.1 (by omega : 1 < (((low ∪ p.1 ∪ p.2).filter
            (fun B => B.card = j + 1)).filter (fun B => Z ⊆ B)).card)
          rw [mem_filter, mem_filter] at hX hY
          obtain ⟨⟨hXF, hXc⟩, hZX⟩ := hX
          obtain ⟨⟨hYF, hYc⟩, hZY⟩ := hY
          have inC : ∀ W ∈ low ∪ p.1 ∪ p.2, W.card = j + 1 → W ∈ C := by
            intro W hW hWc
            rcases mem_union.1 hW with h | h
            · rcases mem_union.1 h with h | h
              · have := (mem_filter.1 h).2; omega
              · have := (mem_powersetCard.1 (hA h)).2; omega
            · exact hD h
          have hXC := hCmem X (inC X hXF hXc)
          have hYC := hCmem Y (inC Y hYF hYc)
          rw [hXc] at hXC
          rw [hYc] at hYC
          have hsX := (mem_filter.1 hXC.2).2
          have hsY := (mem_filter.1 hYC.2).2
          have hcode := gs_code hXc hYc (hsX.trans hsY.symm) hne
          have := card_le_card (subset_inter hZX hZY)
          omega
      · intro p hp q hq hpq
        rw [mem_coe, mem_product, mem_powerset, mem_powerset] at hp hq
        simp only at hpq
        have recA : ∀ (A D : Finset (Finset (Fin n))), A ⊆ Lk → D ⊆ C →
            (low ∪ A ∪ D).filter (fun B => B.card = k) = A := by
          intro A D hA hD
          ext B
          simp only [mem_filter, mem_union]
          constructor
          · rintro ⟨(h | h) | h, hc⟩
            · have := (mem_filter.1 h).2; omega
            · exact h
            · have := (hCmem B (hD h)).1; omega
          · intro h
            exact ⟨Or.inl (Or.inr h), (mem_powersetCard.1 (hA h)).2⟩
        have recD : ∀ (A D : Finset (Finset (Fin n))), A ⊆ Lk → D ⊆ C →
            (low ∪ A ∪ D).filter (fun B => k < B.card) = D := by
          intro A D hA hD
          ext B
          simp only [mem_filter, mem_union]
          constructor
          · rintro ⟨(h | h) | h, hc⟩
            · have := (mem_filter.1 h).2; omega
            · have := (mem_powersetCard.1 (hA h)).2; omega
            · exact h
          · intro h
            exact ⟨Or.inr h, (hCmem B (hD h)).1⟩
        have e1 : p.1 = q.1 := by rw [← recA p.1 p.2 hp.1 hp.2, hpq, recA q.1 q.2 hq.1 hq.2]
        have e2 : p.2 = q.2 := by rw [← recD p.1 p.2 hp.1 hp.2, hpq, recD q.1 q.2 hq.1 hq.2]
        exact Prod.ext e1 e2


/-! ## Propositions U1(i) and U3 (precise forms): relaxation of the upper-half count for down-closed level classes

Plain-language reading (results/t1_reduction.md, proof of Proposition U1(i); U3 is the same argument). Fix k and, for
each level j ≥ k + 2, a class `cls j` of families of j-sets that is closed under taking subfamilies (codes, or light
families). Let
  Ω^𝒞 · 2^{C(n,k)} = Σ_{U upper-closed above k, U_j ∈ cls j for all j ≥ k+2} 2^{C(n,k) − |Forced_k(U)|}
(`omegaC`), c₂ = #(cls (k+2)) (`c2`) and Y_j = Σ_{C ⊆ L_j, C ∈ cls j} 2^{C(n,j−2) − |Int_{j−2}(C)|} (`Yc j`), where
Int_l(C) = {X ∩ Y : X, Y ∈ C, |X ∩ Y| = l} (`IntAt`). Then, for k + 2 ≤ n (`relax_bound`),
  omegaC · 2^{Σ_{k+1 ≤ l ≤ n−2} C(n,l)} ≤ Zlev k · c₂ · Π_{k+3 ≤ j ≤ n} Y_j,
i.e. Ω^𝒞(n) ≤ Z(n,k) · |cls (k+2)| · Π_{j ≥ k+3} Σ_{C ∈ cls j} 2^{−|Int_{j−2}(C)|}, which is U1(i) for codes (with
#codes(L_{k+2})) and U3's product bound for light families.
-/

/-- Level j of a family. -/
def lev (j : ℕ) (W : Finset (Finset α)) : Finset (Finset α) := W.filter (fun B => B.card = j)

/-- Int_l(C): intersections of two members of C of size exactly l. -/
def IntAt (l : ℕ) (C : Finset (Finset α)) : Finset (Finset α) :=
  ((C ×ˢ C).image (fun p => p.1 ∩ p.2)).filter (fun Z => Z.card = l)

variable (α) in
/-- Sets of size in (k, i). -/
def midSets (k i : ℕ) : Finset (Finset α) := (univ : Finset (Finset α)).filter (fun A => k < A.card ∧ A.card < i)

lemma IntAt_mono (l : ℕ) {C C' : Finset (Finset α)} (h : C ⊆ C') : IntAt l C ⊆ IntAt l C' :=
  filter_subset_filter _ (image_subset_image (product_subset_product h h))

lemma card_of_mem_IntAt {l : ℕ} {C : Finset (Finset α)} {Z : Finset α} (hZ : Z ∈ IntAt l C) : Z.card = l :=
  (mem_filter.1 hZ).2

lemma lev_union_left {j : ℕ} {P V : Finset (Finset α)} (hP : ∀ X ∈ P, X.card ≠ j) : lev j (P ∪ V) = lev j V := by
  ext B
  simp only [lev, mem_filter, mem_union]
  constructor
  · rintro ⟨h | h, hc⟩
    · exact absurd hc (hP B h)
    · exact ⟨h, hc⟩
  · rintro ⟨h, hc⟩
    exact ⟨Or.inr h, hc⟩

lemma lev_union_right {j : ℕ} {D V : Finset (Finset α)} (hD : ∀ X ∈ D, X.card = j) (hV : ∀ X ∈ V, X.card ≠ j) :
    lev j (D ∪ V) = D := by
  ext B
  simp only [lev, mem_filter, mem_union]
  constructor
  · rintro ⟨h | h, hc⟩
    · exact h
    · exact absurd hc (hV B h)
  · intro h
    exact ⟨Or.inl h, hD B h⟩

/-- Principal up-set injection for an antitone function (as in G2Intersections). -/
lemma pow_mul_sum_superset_le_anti (s H : Finset (Finset α)) (g : Finset (Finset α) → ℕ)
    (hg : ∀ D D', D ⊆ D' → g D' ≤ g D) :
    2 ^ H.card * ∑ D ∈ s.powerset.filter (fun D => H ⊆ D), g D ≤ ∑ D ∈ s.powerset, g D := by
  set Sd := s.powerset.filter (fun D => H ⊆ D) with hSd
  set T := Sd ×ˢ H.powerset with hT
  have h1 : 2 ^ H.card * ∑ D ∈ Sd, g D = ∑ p ∈ T, g p.1 := by
    rw [hT, sum_product, mul_sum]
    refine sum_congr rfl (fun D _ => ?_)
    simp only [sum_const, card_powerset, smul_eq_mul]
  have h2 : ∑ p ∈ T, g p.1 ≤ ∑ p ∈ T, g (p.1 \ p.2) :=
    sum_le_sum (fun p _ => hg _ _ sdiff_subset)
  have hinj : Set.InjOn (fun p : Finset (Finset α) × Finset (Finset α) => p.1 \ p.2) T := by
    intro p hp q hq hpq
    simp only [mem_coe, hT, mem_product, hSd, mem_filter, mem_powerset] at hp hq
    simp only at hpq
    have hHp : H ⊆ p.1 := hp.1.2
    have hHq : H ⊆ q.1 := hq.1.2
    have hTp : p.2 = H \ (p.1 \ p.2) := by
      ext z
      simp only [mem_sdiff, not_and, not_not]
      constructor
      · intro hz
        exact ⟨hp.2 hz, fun _ => hz⟩
      · rintro ⟨hzH, hz⟩
        exact hz (hHp hzH)
    have hTq : q.2 = H \ (q.1 \ q.2) := by
      ext z
      simp only [mem_sdiff, not_and, not_not]
      constructor
      · intro hz
        exact ⟨hq.2 hz, fun _ => hz⟩
      · rintro ⟨hzH, hz⟩
        exact hz (hHq hzH)
    have e2 : p.2 = q.2 := by rw [hTp, hTq, hpq]
    have e1 : p.1 = q.1 := by
      rw [← sdiff_union_of_subset (hp.2.trans hHp), ← sdiff_union_of_subset (hq.2.trans hHq), hpq, e2]
    exact Prod.ext e1 e2
  have h3 : ∑ p ∈ T, g (p.1 \ p.2) = ∑ D ∈ T.image (fun p => p.1 \ p.2), g D := (sum_image hinj).symm
  have h4 : T.image (fun p => p.1 \ p.2) ⊆ s.powerset := by
    intro D hD
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hD
    simp only [hT, mem_product, hSd, mem_filter, mem_powerset] at hp
    exact mem_powerset.2 (sdiff_subset.trans hp.1.1)
  calc 2 ^ H.card * ∑ D ∈ Sd, g D = ∑ p ∈ T, g p.1 := h1
    _ ≤ ∑ p ∈ T, g (p.1 \ p.2) := h2
    _ = ∑ D ∈ T.image (fun p => p.1 \ p.2), g D := h3
    _ ≤ ∑ D ∈ s.powerset, g D := sum_le_sum_of_subset h4

section relax
variable (k : ℕ) (cls : ℕ → Finset (Finset α) → Prop) [hdec : ∀ j C, Decidable (cls j C)]

/-- The relaxed constraints at levels l < i (Int_l of level l+2 lies in the family) and the classes at levels < i. -/
def GoodR (i : ℕ) (W : Finset (Finset α)) : Prop :=
  (∀ l ∈ Ico (k + 1) i, IntAt l (lev (l + 2) W) ⊆ W) ∧ (∀ j ∈ Ico (k + 2) i, cls j (lev j W))

instance (i : ℕ) (W : Finset (Finset α)) : Decidable (GoodR k cls i W) := by
  unfold GoodR; infer_instance

/-- Weight 2^{C(n,k) − c_k(W_{k+1})}. -/
def wR (W : Finset (Finset α)) : ℕ := 2 ^ ((Fintype.card α).choose k - (hubsAt k (lev (k + 1) W)).card)

/-- Partial sums over completions P of V by sets of size in (k, i). -/
def PhiR (i : ℕ) (V : Finset (Finset α)) : ℕ :=
  ∑ P ∈ (midSets α k i).powerset, if GoodR k cls i (P ∪ V) then wR k (P ∪ V) else 0

variable (α) in
def c2 : ℕ := ((powersetCard (k + 2) (univ : Finset α)).powerset.filter (fun C => cls (k + 2) C)).card

variable (α) in
def Yc (j : ℕ) : ℕ := ∑ C ∈ (powersetCard j (univ : Finset α)).powerset,
  if cls j C then 2 ^ ((Fintype.card α).choose (j - 2) - (IntAt (j - 2) C).card) else 0


/-- The generic step: completions below level i+1 split into a level-i part D and completions below level i. -/
lemma phiR_succ_le (i : ℕ) (hi : k + 1 ≤ i) (V : Finset (Finset α)) (hV : ∀ X ∈ V, i + 1 ≤ X.card) :
    PhiR k cls (i + 1) V ≤ ∑ D ∈ (powersetCard i (univ : Finset α)).powerset,
      if (IntAt i (lev (i + 2) V) ⊆ D ∧ (k + 2 ≤ i → cls i D)) then PhiR k cls i (D ∪ V) else 0 := by
  set Li := powersetCard i (univ : Finset α) with hLi
  have hre : PhiR k cls (i + 1) V = ∑ q ∈ Li.powerset ×ˢ (midSets α k i).powerset,
      (if GoodR k cls (i + 1) (q.2 ∪ q.1 ∪ V) then wR k (q.2 ∪ q.1 ∪ V) else 0) := by
    rw [PhiR]
    apply sum_nbij' (fun P => (P.filter (fun A => A.card = i), P.filter (fun A => A.card < i)))
      (fun q => q.2 ∪ q.1)
    · intro P hP
      rw [mem_powerset] at hP
      rw [mem_product, mem_powerset, mem_powerset]
      constructor
      · intro A hA
        exact mem_powersetCard.2 ⟨subset_univ _, (mem_filter.1 hA).2⟩
      · intro A hA
        have h1 := (mem_filter.1 (hP (mem_filter.1 hA).1)).2
        exact mem_filter.2 ⟨mem_univ _, h1.1, (mem_filter.1 hA).2⟩
    · intro q hq
      rw [mem_product, mem_powerset, mem_powerset] at hq
      rw [mem_powerset]
      intro A hA
      rcases mem_union.1 hA with h | h
      · have := (mem_filter.1 (hq.2 h)).2
        exact mem_filter.2 ⟨mem_univ _, this.1, by omega⟩
      · have := (mem_powersetCard.1 (hq.1 h)).2
        exact mem_filter.2 ⟨mem_univ _, by omega, by omega⟩
    · intro P hP
      rw [mem_powerset] at hP
      ext A
      simp only [mem_union, mem_filter]
      constructor
      · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
      · intro h
        have := (mem_filter.1 (hP h)).2
        by_cases hc : A.card = i
        · exact Or.inr ⟨h, hc⟩
        · exact Or.inl ⟨h, by omega⟩
    · intro q hq
      rw [mem_product, mem_powerset, mem_powerset] at hq
      have e1 : (q.2 ∪ q.1).filter (fun A => A.card = i) = q.1 := by
        ext A
        simp only [mem_filter, mem_union]
        constructor
        · rintro ⟨h | h, hc⟩
          · have := (mem_filter.1 (hq.2 h)).2; omega
          · exact h
        · intro h
          exact ⟨Or.inr h, (mem_powersetCard.1 (hq.1 h)).2⟩
      have e2 : (q.2 ∪ q.1).filter (fun A => A.card < i) = q.2 := by
        ext A
        simp only [mem_filter, mem_union]
        constructor
        · rintro ⟨h | h, hc⟩
          · exact h
          · have := (mem_powersetCard.1 (hq.1 h)).2; omega
        · intro h
          exact ⟨Or.inl h, (mem_filter.1 (hq.2 h)).2.2⟩
      simp only [e1, e2]
    · intro P hP
      rw [mem_powerset] at hP
      have hPsplit : P = P.filter (fun A => A.card < i) ∪ P.filter (fun A => A.card = i) := by
        ext A
        simp only [mem_union, mem_filter]
        constructor
        · intro h
          have := (mem_filter.1 (hP h)).2
          by_cases hc : A.card = i
          · exact Or.inr ⟨h, hc⟩
          · exact Or.inl ⟨h, by omega⟩
        · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
      simp only
      rw [← hPsplit]
  rw [hre, sum_product]
  refine sum_le_sum (fun D hD => ?_)
  rw [mem_powerset] at hD
  have hDc : ∀ X ∈ D, X.card = i := fun X hX => (mem_powersetCard.1 (hD hX)).2
  -- facts about W = P' ∪ D ∪ V
  have key : ∀ P' ∈ (midSets α k i).powerset, GoodR k cls (i + 1) (P' ∪ D ∪ V) →
      (IntAt i (lev (i + 2) V) ⊆ D ∧ (k + 2 ≤ i → cls i D)) ∧ GoodR k cls i (P' ∪ (D ∪ V)) := by
    intro P' hP' hG
    rw [mem_powerset] at hP'
    have hP'c : ∀ X ∈ P', k < X.card ∧ X.card < i := fun X hX => by
      have := (mem_filter.1 (hP' hX)).2; exact this
    have hlevV : lev (i + 2) (P' ∪ D ∪ V) = lev (i + 2) V := by
      rw [union_assoc, lev_union_left (fun X hX => by have := hP'c X hX; omega),
        lev_union_left (fun X hX => by have := hDc X hX; omega)]
    have hlevD : lev i (P' ∪ D ∪ V) = D := by
      rw [union_assoc, lev_union_left (fun X hX => by have := hP'c X hX; omega),
        lev_union_right hDc (fun X hX => by have := hV X hX; omega)]
    refine ⟨⟨?_, fun hk => ?_⟩, ⟨fun l hl => ?_, fun j hj => ?_⟩⟩
    · intro Z hZ
      have hZW := hG.1 i (mem_Ico.2 ⟨hi, by omega⟩) (by rw [hlevV]; exact hZ)
      have hZc := card_of_mem_IntAt hZ
      rw [← hlevD]
      exact mem_filter.2 ⟨hZW, hZc⟩
    · have := hG.2 i (mem_Ico.2 ⟨hk, by omega⟩)
      rwa [hlevD] at this
    · rw [← union_assoc]
      exact hG.1 l (mem_Ico.2 ⟨(mem_Ico.1 hl).1, by have := (mem_Ico.1 hl).2; omega⟩)
    · rw [← union_assoc]
      exact hG.2 j (mem_Ico.2 ⟨(mem_Ico.1 hj).1, by have := (mem_Ico.1 hj).2; omega⟩)
  by_cases hcond : (IntAt i (lev (i + 2) V) ⊆ D ∧ (k + 2 ≤ i → cls i D))
  · rw [if_pos hcond, PhiR]
    refine sum_le_sum (fun P' hP' => ?_)
    simp only
    by_cases hG : GoodR k cls (i + 1) (P' ∪ D ∪ V)
    · rw [if_pos hG, if_pos (key P' hP' hG).2, union_assoc]
    · rw [if_neg hG]; exact Nat.zero_le _
  · rw [if_neg hcond]
    apply le_of_eq
    apply sum_eq_zero
    intro P' hP'
    simp only
    rw [if_neg]
    intro hG
    exact hcond (key P' hP' hG).1

end relax

/-- Upper parts whose levels j ∈ [k+2, n] lie in the classes. -/
def classOK (k : ℕ) (cls : ℕ → Finset (Finset α) → Prop) (U : Finset (Finset α)) : Prop :=
  ∀ j ∈ Ico (k + 2) (Fintype.card α + 1), cls j (lev j U)

instance (k : ℕ) (cls : ℕ → Finset (Finset α) → Prop) [∀ j C, Decidable (cls j C)] (U : Finset (Finset α)) :
    Decidable (classOK k cls U) := by
  unfold classOK; infer_instance

variable (α) in
/-- Ω^𝒞·2^{C(n,k)}: upper-closed U above k with U_j in the class for k+2 ≤ j ≤ n, weight 2^{C(n,k) − |Forced_k(U)|}. -/
def omegaC (k : ℕ) (cls : ℕ → Finset (Finset α) → Prop) [∀ j C, Decidable (cls j C)] : ℕ :=
  ∑ U ∈ (upperFams α k).filter (classOK k cls), 2 ^ ((Fintype.card α).choose k - (forced k U).card)


section relax2
variable (k : ℕ) (cls : ℕ → Finset (Finset α) → Prop) [hdec : ∀ j C, Decidable (cls j C)]

lemma phiR_base (V : Finset (Finset α)) :
    PhiR k cls (k + 1) V = wR k V := by
  have h0 : midSets α k (k + 1) = ∅ := by
    ext A; simp only [midSets, mem_filter, mem_univ, true_and, notMem_empty, iff_false]; omega
  have hG : GoodR k cls (k + 1) V := by
    refine ⟨fun l hl => ?_, fun j hj => ?_⟩
    · have := mem_Ico.1 hl; omega
    · have := mem_Ico.1 hj; omega
  rw [PhiR, h0, powerset_empty, sum_singleton, empty_union, if_pos hG]

/-- First step: PhiR (k+2) V · 2^{C(n,k+1)} ≤ 2^{C(n,k+1) − |Int_{k+1}(V_{k+3})|} · Zlev k. -/
lemma phiR_step1 (V : Finset (Finset α)) (hV : ∀ X ∈ V, k + 2 ≤ X.card) :
    PhiR k cls (k + 2) V * 2 ^ (Fintype.card α).choose (k + 1) ≤
      2 ^ ((Fintype.card α).choose (k + 1) - (IntAt (k + 1) (lev (k + 3) V)).card) * Zlev α k := by
  set H := IntAt (k + 1) (lev (k + 3) V) with hH
  set Lk := powersetCard (k + 1) (univ : Finset α) with hLk
  have hstep := phiR_succ_le k cls (k + 1) le_rfl V hV
  have hsum : (∑ D ∈ Lk.powerset, if (H ⊆ D ∧ (k + 2 ≤ k + 1 → cls (k + 1) D))
      then PhiR k cls (k + 1) (D ∪ V) else 0) =
      ∑ D ∈ Lk.powerset.filter (fun D => H ⊆ D),
        2 ^ ((Fintype.card α).choose k - (hubsAt k D).card) := by
    rw [sum_filter]
    refine sum_congr rfl (fun D hD => ?_)
    have hDc : ∀ X ∈ D, X.card = k + 1 := fun X hX => (mem_powersetCard.1 (mem_powerset.1 hD hX)).2
    have hl : lev (k + 1) (D ∪ V) = D := lev_union_right hDc (fun X hX => by have := hV X hX; omega)
    by_cases h : H ⊆ D
    · rw [if_pos ⟨h, fun h' => absurd h' (by omega)⟩, if_pos h, phiR_base, wR, hl]
    · rw [if_neg (fun h' => h h'.1), if_neg h]
  rw [hsum] at hstep
  have hHL : H ⊆ Lk := by
    intro Z hZ
    exact mem_powersetCard.2 ⟨subset_univ _, card_of_mem_IntAt hZ⟩
  have hk := sum_superset_mul_le k hHL
  have hcard := card_filter_superset_powerset' Lk H hHL
  rw [hcard, hLk, card_powersetCard, card_univ] at hk
  calc PhiR k cls (k + 2) V * 2 ^ (Fintype.card α).choose (k + 1)
      ≤ (∑ D ∈ Lk.powerset.filter (fun D => H ⊆ D), 2 ^ ((Fintype.card α).choose k - (hubsAt k D).card)) *
          2 ^ (Fintype.card α).choose (k + 1) := Nat.mul_le_mul_right _ hstep
    _ ≤ Zlev α k * 2 ^ ((Fintype.card α).choose (k + 1) - H.card) := hk
    _ = 2 ^ ((Fintype.card α).choose (k + 1) - H.card) * Zlev α k := mul_comm _ _

/-- Down-closed classes. -/
def DownClosed : Prop := ∀ j (C C' : Finset (Finset α)), C' ⊆ C → cls j C → cls j C'

/-- The closed-form bound for i ≥ k + 3. -/
def Bc (i : ℕ) (V : Finset (Finset α)) : ℕ :=
  2 ^ ((Fintype.card α).choose (i - 1) - (IntAt (i - 1) (lev (i + 1) V)).card) *
  2 ^ ((Fintype.card α).choose (i - 2) - (IntAt (i - 2) (lev i V)).card) *
  (Zlev α k * c2 α k cls * ∏ j ∈ Ico (k + 3) i, Yc α cls j)

/-- Second step: PhiR (k+3) V · 2^{C(n,k+1) + C(n,k+2)} ≤ Bc (k+3) V. -/
lemma phiR_step2 (hcls : DownClosed cls) (V : Finset (Finset α)) (hV : ∀ X ∈ V, k + 3 ≤ X.card) :
    PhiR k cls (k + 3) V * 2 ^ (∑ l ∈ Ico (k + 1) (k + 3), (Fintype.card α).choose l) ≤ Bc k cls (k + 3) V := by
  set H := IntAt (k + 2) (lev (k + 4) V) with hH
  set L2 := powersetCard (k + 2) (univ : Finset α) with hL2
  set E := 2 ^ ((Fintype.card α).choose (k + 1) - (IntAt (k + 1) (lev (k + 3) V)).card) * Zlev α k with hE
  have hstep := phiR_succ_le k cls (k + 2) (by omega) V hV
  have hterm : ∀ D ∈ L2.powerset,
      (if (H ⊆ D ∧ (k + 2 ≤ k + 2 → cls (k + 2) D)) then PhiR k cls (k + 2) (D ∪ V) else 0) *
        2 ^ (Fintype.card α).choose (k + 1) ≤ (if H ⊆ D then (if cls (k + 2) D then 1 else 0) else 0) * E := by
    intro D hD
    have hDc : ∀ X ∈ D, X.card = k + 2 := fun X hX => (mem_powersetCard.1 (mem_powerset.1 hD hX)).2
    by_cases h : H ⊆ D ∧ cls (k + 2) D
    · rw [if_pos ⟨h.1, fun _ => h.2⟩, if_pos h.1, if_pos h.2, one_mul]
      have h1 := phiR_step1 k cls (D ∪ V) (fun X hX => by
        rcases mem_union.1 hX with hX | hX
        · rw [hDc X hX]
        · have := hV X hX; omega)
      have hl : lev (k + 3) (D ∪ V) = lev (k + 3) V :=
        lev_union_left (fun X hX => by rw [hDc X hX]; omega)
      rwa [hl] at h1
    · rw [if_neg (fun h' => h ⟨h'.1, h'.2 le_rfl⟩)]
      simp only [zero_mul, Nat.zero_le]
  have hcount : 2 ^ H.card * ∑ D ∈ L2.powerset.filter (fun D => H ⊆ D), (if cls (k + 2) D then 1 else 0) ≤
      c2 α k cls := by
    have := pow_mul_sum_superset_le_anti L2 H (fun D => if cls (k + 2) D then 1 else 0) (by
      intro D D' hDD'
      by_cases h : cls (k + 2) D'
      · rw [if_pos h, if_pos (hcls _ _ _ hDD' h)]
      · rw [if_neg h]; exact Nat.zero_le _)
    rw [c2, card_filter]
    exact this
  have hHL : H ⊆ L2 := by
    intro Z hZ
    exact mem_powersetCard.2 ⟨subset_univ _, card_of_mem_IntAt hZ⟩
  have hHle : H.card ≤ (Fintype.card α).choose (k + 2) := by
    have := card_le_card hHL; rwa [hL2, card_powersetCard, card_univ] at this
  have hpow : 2 ^ (Fintype.card α).choose (k + 2) =
      2 ^ H.card * 2 ^ ((Fintype.card α).choose (k + 2) - H.card) := by
    rw [← pow_add, Nat.add_sub_cancel' hHle]
  have hS : ∑ l ∈ Ico (k + 1) (k + 3), (Fintype.card α).choose l =
      (Fintype.card α).choose (k + 1) + (Fintype.card α).choose (k + 2) := by
    rw [sum_Ico_succ_top (by omega : k + 1 ≤ k + 2), sum_Ico_succ_top (le_refl (k + 1)), Ico_self, sum_empty,
      zero_add]
  set Sg := ∑ D ∈ L2.powerset.filter (fun D => H ⊆ D), (if cls (k + 2) D then 1 else 0) with hSg
  calc PhiR k cls (k + 3) V * 2 ^ (∑ l ∈ Ico (k + 1) (k + 3), (Fintype.card α).choose l)
      = (PhiR k cls (k + 3) V * 2 ^ (Fintype.card α).choose (k + 1)) * 2 ^ (Fintype.card α).choose (k + 2) := by
        rw [hS, pow_add, mul_assoc]
    _ ≤ (∑ D ∈ L2.powerset, (if (H ⊆ D ∧ (k + 2 ≤ k + 2 → cls (k + 2) D)) then PhiR k cls (k + 2) (D ∪ V) else 0) *
          2 ^ (Fintype.card α).choose (k + 1)) * 2 ^ (Fintype.card α).choose (k + 2) := by
        rw [← sum_mul]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hstep)
    _ ≤ (∑ D ∈ L2.powerset, (if H ⊆ D then (if cls (k + 2) D then 1 else 0) else 0) * E) *
          2 ^ (Fintype.card α).choose (k + 2) := Nat.mul_le_mul_right _ (sum_le_sum hterm)
    _ = (Sg * E) * (2 ^ H.card * 2 ^ ((Fintype.card α).choose (k + 2) - H.card)) := by
        rw [← sum_mul, ← sum_filter, hpow]
    _ = (2 ^ H.card * Sg) * (E * 2 ^ ((Fintype.card α).choose (k + 2) - H.card)) := by ring
    _ ≤ c2 α k cls * (E * 2 ^ ((Fintype.card α).choose (k + 2) - H.card)) := Nat.mul_le_mul_right _ hcount
    _ = Bc k cls (k + 3) V := by
        rw [Bc, hE]
        simp only [show k + 3 - 1 = k + 2 by omega, show k + 3 + 1 = k + 4 by omega,
          show k + 3 - 2 = k + 1 by omega, Ico_self, prod_empty, mul_one]
        ring

/-- General step for i ≥ k + 3. -/
lemma phiR_stepGen (hcls : DownClosed cls) (i : ℕ) (hi : k + 3 ≤ i)
    (ih : ∀ V : Finset (Finset α), (∀ X ∈ V, i ≤ X.card) →
      PhiR k cls i V * 2 ^ (∑ l ∈ Ico (k + 1) i, (Fintype.card α).choose l) ≤ Bc k cls i V)
    (V : Finset (Finset α)) (hV : ∀ X ∈ V, i + 1 ≤ X.card) :
    PhiR k cls (i + 1) V * 2 ^ (∑ l ∈ Ico (k + 1) (i + 1), (Fintype.card α).choose l) ≤ Bc k cls (i + 1) V := by
  set H := IntAt i (lev (i + 2) V) with hH
  set Li := powersetCard i (univ : Finset α) with hLi
  set S := ∑ l ∈ Ico (k + 1) i, (Fintype.card α).choose l with hS
  set R := Zlev α k * c2 α k cls * ∏ j ∈ Ico (k + 3) i, Yc α cls j with hR
  set E := 2 ^ ((Fintype.card α).choose (i - 1) - (IntAt (i - 1) (lev (i + 1) V)).card) * R with hE
  set g : Finset (Finset α) → ℕ := fun D =>
    if cls i D then 2 ^ ((Fintype.card α).choose (i - 2) - (IntAt (i - 2) D).card) else 0 with hg
  have hstep := phiR_succ_le k cls i (by omega) V hV
  have hterm : ∀ D ∈ Li.powerset,
      (if (H ⊆ D ∧ (k + 2 ≤ i → cls i D)) then PhiR k cls i (D ∪ V) else 0) * 2 ^ S ≤
        (if H ⊆ D then g D else 0) * E := by
    intro D hD
    have hDc : ∀ X ∈ D, X.card = i := fun X hX => (mem_powersetCard.1 (mem_powerset.1 hD hX)).2
    by_cases h : H ⊆ D ∧ cls i D
    · rw [if_pos ⟨h.1, fun _ => h.2⟩, if_pos h.1]
      have h1 := ih (D ∪ V) (fun X hX => by
        rcases mem_union.1 hX with hX | hX
        · rw [hDc X hX]
        · have := hV X hX; omega)
      have hl1 : lev (i + 1) (D ∪ V) = lev (i + 1) V := lev_union_left (fun X hX => by rw [hDc X hX]; omega)
      have hl0 : lev i (D ∪ V) = D := lev_union_right hDc (fun X hX => by have := hV X hX; omega)
      rw [Bc, hl1, hl0] at h1
      simp only [hg, if_pos h.2]
      calc PhiR k cls i (D ∪ V) * 2 ^ S ≤ _ := h1
        _ = 2 ^ ((Fintype.card α).choose (i - 2) - (IntAt (i - 2) D).card) * E := by rw [hE]; ring
    · rw [if_neg (fun h' => h ⟨h'.1, h'.2 (by omega)⟩)]
      simp only [zero_mul, Nat.zero_le]
  have hY : 2 ^ H.card * ∑ D ∈ Li.powerset.filter (fun D => H ⊆ D), g D ≤ Yc α cls i := by
    have := pow_mul_sum_superset_le_anti Li H g (by
      intro D D' hDD'
      simp only [hg]
      by_cases h : cls i D'
      · rw [if_pos h, if_pos (hcls _ _ _ hDD' h)]
        exact Nat.pow_le_pow_right (by norm_num)
          (Nat.sub_le_sub_left (card_le_card (IntAt_mono _ hDD')) _)
      · rw [if_neg h]; exact Nat.zero_le _)
    exact this
  have hHL : H ⊆ Li := by
    intro Z hZ
    exact mem_powersetCard.2 ⟨subset_univ _, card_of_mem_IntAt hZ⟩
  have hHle : H.card ≤ (Fintype.card α).choose i := by
    have := card_le_card hHL; rwa [hLi, card_powersetCard, card_univ] at this
  have hpow : 2 ^ (Fintype.card α).choose i = 2 ^ H.card * 2 ^ ((Fintype.card α).choose i - H.card) := by
    rw [← pow_add, Nat.add_sub_cancel' hHle]
  have hS1 : ∑ l ∈ Ico (k + 1) (i + 1), (Fintype.card α).choose l = S + (Fintype.card α).choose i := by
    rw [sum_Ico_succ_top (by omega)]
  set Sg := ∑ D ∈ Li.powerset.filter (fun D => H ⊆ D), g D with hSg
  calc PhiR k cls (i + 1) V * 2 ^ (∑ l ∈ Ico (k + 1) (i + 1), (Fintype.card α).choose l)
      = (PhiR k cls (i + 1) V * 2 ^ S) * 2 ^ (Fintype.card α).choose i := by rw [hS1, pow_add, mul_assoc]
    _ ≤ (∑ D ∈ Li.powerset, (if (H ⊆ D ∧ (k + 2 ≤ i → cls i D)) then PhiR k cls i (D ∪ V) else 0) * 2 ^ S) *
          2 ^ (Fintype.card α).choose i := by
        rw [← sum_mul]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hstep)
    _ ≤ (∑ D ∈ Li.powerset, (if H ⊆ D then g D else 0) * E) * 2 ^ (Fintype.card α).choose i :=
        Nat.mul_le_mul_right _ (sum_le_sum hterm)
    _ = (Sg * E) * (2 ^ H.card * 2 ^ ((Fintype.card α).choose i - H.card)) := by
        rw [← sum_mul, ← sum_filter, hpow]
    _ = (2 ^ H.card * Sg) * (E * 2 ^ ((Fintype.card α).choose i - H.card)) := by ring
    _ ≤ Yc α cls i * (E * 2 ^ ((Fintype.card α).choose i - H.card)) := Nat.mul_le_mul_right _ hY
    _ = Bc k cls (i + 1) V := by
        rw [Bc, hE, hR, prod_Ico_succ_top (by omega)]
        simp only [Nat.add_sub_cancel, show i + 1 - 2 = i - 1 by omega]
        ring

/-- The closed form at every level i ≥ k + 3. -/
lemma phiR_closed (hcls : DownClosed cls) (i : ℕ) (hi : k + 3 ≤ i) :
    ∀ V : Finset (Finset α), (∀ X ∈ V, i ≤ X.card) →
      PhiR k cls i V * 2 ^ (∑ l ∈ Ico (k + 1) i, (Fintype.card α).choose l) ≤ Bc k cls i V := by
  induction i, hi using Nat.le_induction with
  | base => exact fun V hV => phiR_step2 k cls hcls V hV
  | succ i hi ih => exact fun V hV => phiR_stepGen k cls hcls i hi ih V hV

/-- Upper-closed families with classes satisfy the relaxed constraints, and pay at least the hub weight. -/
lemma omegaC_le_phiR : omegaC α k cls ≤ PhiR k cls (Fintype.card α + 1) ∅ := by
  have key : ∀ U ∈ upperFams α k, classOK k cls U →
      2 ^ ((Fintype.card α).choose k - (forced k U).card) ≤
        (if GoodR k cls (Fintype.card α + 1) (U ∪ ∅) then wR k (U ∪ ∅) else 0) := by
    intro U hU hcl
    rw [upperFams, mem_filter] at hU
    obtain ⟨-, hUc, hUcl⟩ := hU
    rw [union_empty]
    have hG : GoodR k cls (Fintype.card α + 1) U := by
      refine ⟨fun l hl => ?_, fun j hj => hcl j hj⟩
      intro Z hZ
      rw [IntAt, mem_filter, mem_image] at hZ
      obtain ⟨⟨p, hp, rfl⟩, hZc⟩ := hZ
      rw [mem_product] at hp
      have h1 := (mem_filter.1 hp.1).1
      have h2 := (mem_filter.1 hp.2).1
      exact hUcl _ h1 _ h2 (by rw [hZc]; exact (mem_Ico.1 hl).1)
    rw [if_pos hG, wR]
    apply Nat.pow_le_pow_right (by norm_num)
    apply Nat.sub_le_sub_left
    apply card_le_card
    intro A hA
    -- a hub of U_{k+1} is the intersection of two of its members
    rw [hubsAt, mem_filter, mem_powersetCard] at hA
    obtain ⟨⟨-, hAc⟩, h2⟩ := hA
    obtain ⟨B, hB, B', hB', hne⟩ := one_lt_card.1 (by omega : 1 < ((lev (k + 1) U).filter
      (fun B => A ⊆ B)).card)
    rw [mem_filter, lev, mem_filter] at hB hB'
    obtain ⟨⟨hBU, hBc⟩, hAB⟩ := hB
    obtain ⟨⟨hB'U, hB'c⟩, hAB'⟩ := hB'
    have hle : (B ∩ B').card ≤ k := by
      by_contra hgt
      rw [not_le] at hgt
      have e1 : B ∩ B' = B := eq_of_subset_of_card_le inter_subset_left (by omega)
      have e2 : B ∩ B' = B' := eq_of_subset_of_card_le inter_subset_right (by omega)
      exact hne (e1.symm.trans e2)
    have hEq : A = B ∩ B' := eq_of_subset_of_card_le (subset_inter hAB hAB') (by omega)
    exact mem_filter.2 ⟨mem_image.2 ⟨(B, B'), mem_product.2 ⟨hBU, hB'U⟩, hEq.symm⟩, hAc⟩
  have hsub : upperFams α k ⊆ (midSets α k (Fintype.card α + 1)).powerset := by
    intro U hU
    rw [upperFams, mem_filter] at hU
    rw [mem_powerset]
    intro X hX
    exact mem_filter.2 ⟨mem_univ _, hU.2.1 X hX, by have := card_le_univ X; omega⟩
  rw [omegaC, PhiR, sum_filter]
  refine le_trans (sum_le_sum (g := fun U =>
    if GoodR k cls (Fintype.card α + 1) (U ∪ ∅) then wR k (U ∪ ∅) else 0) ?_) (sum_le_sum_of_subset hsub)
  intro U hU
  by_cases h : classOK k cls U
  · rw [if_pos h]; exact key U hU h
  · rw [if_neg h]; exact Nat.zero_le _

/-- **Propositions U1(i)/U3, precise form** (k + 2 ≤ n, classes closed under subfamilies):
omegaC · 2^{Σ_{k+1 ≤ l ≤ n−2} C(n,l)} ≤ Zlev k · c₂ · Π_{k+3 ≤ j ≤ n} Y_j. -/
theorem relax_bound (hcls : DownClosed cls) (hkn : k + 2 ≤ Fintype.card α) :
    omegaC α k cls * 2 ^ (∑ l ∈ Ico (k + 1) (Fintype.card α - 1), (Fintype.card α).choose l) ≤
      Zlev α k * c2 α k cls * ∏ j ∈ Ico (k + 3) (Fintype.card α + 1), Yc α cls j := by
  set n := Fintype.card α with hn
  have h := phiR_closed k cls hcls (n + 1) (by omega) ∅ (by simp)
  have hB : Bc k cls (n + 1) ∅ = 2 ^ n.choose n * 2 ^ n.choose (n - 1) *
      (Zlev α k * c2 α k cls * ∏ j ∈ Ico (k + 3) (n + 1), Yc α cls j) := by
    rw [Bc]
    have e1 : IntAt (n + 1 - 1) (lev (n + 1 + 1) (∅ : Finset (Finset α))) = ∅ := by
      simp [IntAt, lev]
    have e2 : IntAt (n + 1 - 2) (lev (n + 1) (∅ : Finset (Finset α))) = ∅ := by
      simp [IntAt, lev]
    rw [e1, e2, card_empty, Nat.sub_zero, Nat.sub_zero, Nat.add_sub_cancel, show n + 1 - 2 = n - 1 by omega]
  have hS : ∑ l ∈ Ico (k + 1) (n + 1), n.choose l =
      (∑ l ∈ Ico (k + 1) (n - 1), n.choose l) + n.choose (n - 1) + n.choose n := by
    rw [sum_Ico_succ_top (by omega)]
    have : n = (n - 1) + 1 := by omega
    conv_lhs => rw [this]
    rw [sum_Ico_succ_top (by omega)]
    rw [← this]
  rw [hB, hS, pow_add, pow_add] at h
  have hO := omegaC_le_phiR k cls
  set T := ∑ l ∈ Ico (k + 1) (n - 1), n.choose l
  set Q := Zlev α k * c2 α k cls * ∏ j ∈ Ico (k + 3) (n + 1), Yc α cls j
  have hpos : 0 < 2 ^ n.choose n * 2 ^ n.choose (n - 1) := by positivity
  have h2 : (omegaC α k cls * 2 ^ T) * (2 ^ n.choose n * 2 ^ n.choose (n - 1)) ≤
      Q * (2 ^ n.choose n * 2 ^ n.choose (n - 1)) := by
    calc (omegaC α k cls * 2 ^ T) * (2 ^ n.choose n * 2 ^ n.choose (n - 1))
        ≤ (PhiR k cls (n + 1) ∅ * 2 ^ T) * (2 ^ n.choose n * 2 ^ n.choose (n - 1)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hO)
      _ = PhiR k cls (n + 1) ∅ * (2 ^ T * 2 ^ n.choose (n - 1) * 2 ^ n.choose n) := by ring
      _ ≤ 2 ^ n.choose n * 2 ^ n.choose (n - 1) * Q := h
      _ = Q * (2 ^ n.choose n * 2 ^ n.choose (n - 1)) := by ring
  exact Nat.le_of_mul_le_mul_right h2 hpos

end relax2


/-- Codes: no two members of a family of j-sets share a (j−1)-subset, i.e. |X ∩ Y| ≤ j − 2 for X ≠ Y. -/
def isCode (j : ℕ) (C : Finset (Finset α)) : Prop := ∀ X ∈ C, ∀ Y ∈ C, X ≠ Y → (X ∩ Y).card + 2 ≤ j

instance (j : ℕ) (C : Finset (Finset α)) : Decidable (isCode j C) := by
  unfold isCode; infer_instance

lemma isCode_downClosed : DownClosed (fun j (C : Finset (Finset α)) => isCode j C) :=
  fun _ _ _ hC'C hC X hX Y hY hne => hC X (hC'C hX) Y (hC'C hY) hne

/-- **Proposition U1(i)** (integer form): for code levels, with k + 2 ≤ n,
Ω^{code}·2^{C(n,k)}·2^{Σ_{k+1 ≤ l ≤ n−2} C(n,l)} ≤ Zlev k · #codes(L_{k+2}) · Π_{k+3 ≤ j ≤ n} Y_j. -/
theorem u1_codes (k : ℕ) (hkn : k + 2 ≤ Fintype.card α) :
    omegaC α k (fun j C => isCode j C) * 2 ^ (∑ l ∈ Ico (k + 1) (Fintype.card α - 1), (Fintype.card α).choose l) ≤
      Zlev α k * c2 α k (fun j C => isCode j C) *
        ∏ j ∈ Ico (k + 3) (Fintype.card α + 1), Yc α (fun j C => isCode j C) j :=
  relax_bound k _ isCode_downClosed hkn


/-- **Theorem R restricted to a class of upper parts** (integer form, k = m + 1 ≥ 1): for any predicate `goodU` on
upper parts U = F_{>k}, the ∩-closed families with `goodU (F_{>k})` number at most
2·Π_{i<k} Z(n,i)·Σ_{U upper-closed, goodU U} 2^{−|Forced_k(U)|}, i.e.
#{F}·2^{Σ_{i<k} C(n,i)}·2^{C(n,k)} ≤ 2·Π_{i<k} Zlev i · Σ_U 2^{C(n,k) − |Forced_k(U)|}. -/
theorem theoremR_restricted (m : ℕ) (goodU : Finset (Finset α) → Prop) [DecidablePred goodU] :
    ((Davis.ICFam α).filter (fun F => goodU (F.filter (fun B => m + 1 < B.card)))).card *
        2 ^ (∑ i ∈ range (m + 1), (Fintype.card α).choose i) * 2 ^ (Fintype.card α).choose (m + 1) ≤
      2 * (∏ i ∈ range (m + 1), Zlev α i) *
        ∑ U ∈ (upperFams α (m + 1)).filter goodU, 2 ^ ((Fintype.card α).choose (m + 1) - (forced (m + 1) U).card) := by
  set G := G2Trunc α m with hG
  set Lk := powersetCard (m + 1) (univ : Finset α) with hLk
  set PF := ((upperFams α (m + 1)).filter goodU ×ˢ Lk.powerset).filter (fun q => forced (m + 1) q.1 ⊆ q.2)
    with hPF
  set w : Finset (Finset α) → ℕ := fun D => 2 ^ ((Fintype.card α).choose m - (hubsAt m D).card) with hw
  set T := (G ×ˢ PF).filter (fun r => hubsAt m r.2.2 ⊆ r.1) with hT
  -- R1: ∩-closed families inject into T
  have hR1 : ((Davis.ICFam α).filter (fun F => goodU (F.filter (fun B => m + 1 < B.card)))).card ≤ T.card := by
    apply card_le_card_of_injOn (fun F => (F.filter (fun B => B.card ≤ m),
      (F.filter (fun B => m + 1 < B.card), F.filter (fun B => B.card = m + 1))))
    · intro F hF
      rw [mem_coe, mem_filter, Davis.ICFam, mem_filter] at hF
      have hIC := hF.1.2
      have hgood := hF.2
      rw [mem_coe, hT, mem_filter, mem_product]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [hG, G2Trunc, mem_filter]
        refine ⟨mem_univ _, fun X hX => (mem_filter.1 hX).2, fun j hj => ?_⟩
        have hfilt : (F.filter (fun B => B.card ≤ m)).filter (fun B => B.card = j + 1) =
            F.filter (fun B => B.card = j + 1) := by
          ext B
          simp only [mem_filter]
          constructor
          · rintro ⟨⟨hB, -⟩, hBc⟩
            exact ⟨hB, hBc⟩
          · rintro ⟨hB, hBc⟩
            exact ⟨⟨hB, by omega⟩, hBc⟩
        rw [hfilt]
        intro A hA
        exact mem_filter.2 ⟨hubsAt_subset_of_interClosed hIC j hA, by rw [card_of_mem_hubsAt hA]; omega⟩
      · rw [hPF, mem_filter, mem_product, mem_filter, upperFams, mem_filter, mem_powerset]
        refine ⟨⟨⟨⟨mem_univ _, fun X hX => (mem_filter.1 hX).2, ?_⟩, hgood⟩, ?_⟩, ?_⟩
        · intro X hX Y hY hXY
          exact mem_filter.2 ⟨hIC X (mem_filter.1 hX).1 Y (mem_filter.1 hY).1, hXY⟩
        · intro X hX
          exact mem_powersetCard.2 ⟨subset_univ _, (mem_filter.1 hX).2⟩
        · intro Z hZ
          rw [forced, mem_filter, mem_image] at hZ
          obtain ⟨⟨p, hp, rfl⟩, hZc⟩ := hZ
          rw [mem_product] at hp
          exact mem_filter.2 ⟨hIC p.1 (mem_filter.1 hp.1).1 p.2 (mem_filter.1 hp.2).1, hZc⟩
      · intro A hA
        exact mem_filter.2 ⟨hubsAt_subset_of_interClosed hIC m hA, by rw [card_of_mem_hubsAt hA]⟩
    · intro F _ F' _ hFF
      simp only [Prod.mk.injEq] at hFF
      obtain ⟨h1, h2, h3⟩ := hFF
      have hsplit : ∀ K : Finset (Finset α), K = K.filter (fun B => B.card ≤ m) ∪
          (K.filter (fun B => m + 1 < B.card) ∪ K.filter (fun B => B.card = m + 1)) := by
        intro K
        ext B
        simp only [mem_union, mem_filter]
        constructor
        · intro hB
          by_cases h1 : B.card ≤ m
          · exact Or.inl ⟨hB, h1⟩
          · by_cases h2 : B.card = m + 1
            · exact Or.inr (Or.inr ⟨hB, h2⟩)
            · exact Or.inr (Or.inl ⟨hB, by omega⟩)
        · rintro (⟨hB, -⟩ | ⟨hB, -⟩ | ⟨hB, -⟩) <;> exact hB
      rw [hsplit F, hsplit F', h1, h2, h3]
  -- R2: |T|·2^{C(n,m)} ≤ |G|·Σ_q w(q.2)
  have hTcard : T.card = ∑ q ∈ PF, (G.filter (fun P => hubsAt m q.2 ⊆ P)).card := by
    rw [hT, card_filter, sum_product, sum_comm]
    refine sum_congr rfl (fun q _ => ?_)
    rw [card_filter]
  have hR2 : T.card * 2 ^ (Fintype.card α).choose m ≤ G.card * ∑ q ∈ PF, w q.2 := by
    rw [hTcard, sum_mul, mul_sum]
    exact sum_le_sum (fun q _ => card_filter_hubs_mul_le m q.2)
  -- R3: (Σ_q w(q.2))·2^{C(n,m+1)} ≤ Zlev m · |PF|
  have hsumPF : ∑ q ∈ PF, w q.2 = ∑ U ∈ (upperFams α (m + 1)).filter goodU,
      ∑ D ∈ Lk.powerset.filter (fun D => forced (m + 1) U ⊆ D), w D := by
    rw [hPF, sum_filter, sum_product]
    refine sum_congr rfl (fun U _ => ?_)
    rw [sum_filter]
  have hcardPF : PF.card = ∑ U ∈ (upperFams α (m + 1)).filter goodU,
      (Lk.powerset.filter (fun D => forced (m + 1) U ⊆ D)).card := by
    rw [hPF, card_filter, sum_product]
    refine sum_congr rfl (fun U _ => ?_)
    rw [card_filter]
  have hR3 : (∑ q ∈ PF, w q.2) * 2 ^ (Fintype.card α).choose (m + 1) ≤ Zlev α m * PF.card := by
    rw [hsumPF, hcardPF, sum_mul, mul_sum]
    refine sum_le_sum (fun U _ => ?_)
    have hH : forced (m + 1) U ⊆ Lk := by
      intro Z hZ
      exact mem_powersetCard.2 ⟨subset_univ _, (mem_filter.1 hZ).2⟩
    exact sum_superset_mul_le m hH
  -- R4: |PF| = Σ_U 2^{C(n,k) − |Forced_k(U)|}, and the G₂ product below level m
  have hR4 : PF.card ≤ ∑ U ∈ (upperFams α (m + 1)).filter goodU,
      2 ^ ((Fintype.card α).choose (m + 1) - (forced (m + 1) U).card) := by
    rw [hcardPF]
    refine le_of_eq (sum_congr rfl (fun U _ => ?_))
    have hH : forced (m + 1) U ⊆ Lk := by
      intro Z hZ
      exact mem_powersetCard.2 ⟨subset_univ _, (mem_filter.1 hZ).2⟩
    rw [card_filter_superset_powerset' _ _ hH, hLk, card_powersetCard, card_univ]
  have hG2 := card_G2Trunc_le (α := α) m
  rw [sum_range_succ, prod_range_succ, pow_add]
  set N0 := ((Davis.ICFam α).filter (fun F => goodU (F.filter (fun B => m + 1 < B.card)))).card
  set SU := ∑ U ∈ (upperFams α (m + 1)).filter goodU,
    2 ^ ((Fintype.card α).choose (m + 1) - (forced (m + 1) U).card)
  set Sm := ∑ i ∈ range m, (Fintype.card α).choose i
  set W := ∑ q ∈ PF, w q.2
  calc N0 * (2 ^ Sm * 2 ^ (Fintype.card α).choose m) * 2 ^ (Fintype.card α).choose (m + 1)
      = (N0 * 2 ^ (Fintype.card α).choose m) * 2 ^ Sm * 2 ^ (Fintype.card α).choose (m + 1) := by ring
    _ ≤ (T.card * 2 ^ (Fintype.card α).choose m) * 2 ^ Sm * 2 ^ (Fintype.card α).choose (m + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hR1))
    _ ≤ (G.card * W) * 2 ^ Sm * 2 ^ (Fintype.card α).choose (m + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hR2)
    _ = (G.card * 2 ^ Sm) * (W * 2 ^ (Fintype.card α).choose (m + 1)) := by ring
    _ ≤ (2 * ∏ i ∈ range m, Zlev α i) * (Zlev α m * PF.card) := Nat.mul_le_mul hG2 hR3
    _ ≤ (2 * ∏ i ∈ range m, Zlev α i) * (Zlev α m * SU) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hR4)
    _ = 2 * ((∏ i ∈ range m, Zlev α i) * Zlev α m) * SU := by ring


/-- **Corollary U2, exact form** (integer form, k = m + 1, k + 2 ≤ n): the ∩-closed families whose levels
j ∈ [k+2, n] are codes number at most 2·Π_{i<k} Z(n,i) · Z(n,k) · #codes(L_{k+2}) · Π_{k+3 ≤ j ≤ n} Y_j. -/
theorem u2_codes (m : ℕ) (hkn : m + 1 + 2 ≤ Fintype.card α) :
    ((Davis.ICFam α).filter (fun F => classOK (m + 1) (fun j C => isCode j C)
        (F.filter (fun B => m + 1 < B.card)))).card *
      2 ^ (∑ i ∈ range (m + 1), (Fintype.card α).choose i) * 2 ^ (Fintype.card α).choose (m + 1) *
      2 ^ (∑ l ∈ Ico (m + 1 + 1) (Fintype.card α - 1), (Fintype.card α).choose l) ≤
    2 * (∏ i ∈ range (m + 1), Zlev α i) *
      (Zlev α (m + 1) * c2 α (m + 1) (fun j C => isCode j C) *
        ∏ j ∈ Ico (m + 1 + 3) (Fintype.card α + 1), Yc α (fun j C => isCode j C) j) := by
  have h1 := theoremR_restricted (α := α) m (classOK (m + 1) (fun j C => isCode j C))
  have h2 := u1_codes (α := α) (m + 1) hkn
  have hom : ∑ U ∈ (upperFams α (m + 1)).filter (classOK (m + 1) (fun j C => isCode j C)),
      2 ^ ((Fintype.card α).choose (m + 1) - (forced (m + 1) U).card) = omegaC α (m + 1) (fun j C => isCode j C) := rfl
  rw [hom] at h1
  calc _ ≤ (2 * (∏ i ∈ range (m + 1), Zlev α i) * omegaC α (m + 1) (fun j C => isCode j C)) *
        2 ^ (∑ l ∈ Ico (m + 1 + 1) (Fintype.card α - 1), (Fintype.card α).choose l) := Nat.mul_le_mul_right _ h1
    _ = 2 * (∏ i ∈ range (m + 1), Zlev α i) * (omegaC α (m + 1) (fun j C => isCode j C) *
        2 ^ (∑ l ∈ Ico (m + 1 + 1) (Fintype.card α - 1), (Fintype.card α).choose l)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h2


/-- **Theorem L1, lower bound** (Graham–Sloane): the number of codes in L_{k+1} on Fin n is at least
2^{⌈C(n,k+1)/n⌉}. -/
theorem codes_lower (n k : ℕ) (hn : 1 ≤ n) :
    2 ^ ((n.choose (k + 1) + n - 1) / n) ≤
      ((powersetCard (k + 1) (univ : Finset (Fin n))).powerset.filter (fun C => isCode (k + 1) C)).card := by
  obtain ⟨r, hr⟩ := exists_big_class n (k + 1) hn
  set Cr := (powersetCard (k + 1) (univ : Finset (Fin n))).filter (fun X => gsSum X = r) with hCr
  have hsub : Cr.powerset ⊆ (powersetCard (k + 1) (univ : Finset (Fin n))).powerset.filter
      (fun C => isCode (k + 1) C) := by
    intro D hD
    rw [mem_powerset] at hD
    refine mem_filter.2 ⟨mem_powerset.2 (hD.trans (filter_subset _ _)), ?_⟩
    intro X hX Y hY hne
    have hXc := (mem_powersetCard.1 (mem_filter.1 (hD hX)).1).2
    have hYc := (mem_powersetCard.1 (mem_filter.1 (hD hY)).1).2
    have hsX := (mem_filter.1 (hD hX)).2
    have hsY := (mem_filter.1 (hD hY)).2
    have := gs_code hXc hYc (hsX.trans hsY.symm) hne
    omega
  have hle : (n.choose (k + 1) + n - 1) / n ≤ Cr.card := by
    have hlt : (n.choose (k + 1) + n - 1) / n < Cr.card + 1 := by
      rw [Nat.div_lt_iff_lt_mul (by omega), add_mul, one_mul, mul_comm Cr.card n]
      omega
    omega
  calc 2 ^ ((n.choose (k + 1) + n - 1) / n) ≤ 2 ^ Cr.card := Nat.pow_le_pow_right (by norm_num) hle
    _ = Cr.powerset.card := (card_powerset Cr).symm
    _ ≤ _ := card_le_card hsub

/-- Codes in L_{k+1} have no hubs at level k, so they contribute weight 2^{C(n,k)} each:
2^{C(n,k)}·#codes(L_{k+1}) ≤ Zlev k. -/
theorem pow_mul_codes_le_Zlev (k : ℕ) :
    2 ^ (Fintype.card α).choose k *
      ((powersetCard (k + 1) (univ : Finset α)).powerset.filter (fun C => isCode (k + 1) C)).card ≤ Zlev α k := by
  rw [Zlev, mul_comm, ← smul_eq_mul, ← sum_const]
  calc ∑ D ∈ (powersetCard (k + 1) (univ : Finset α)).powerset.filter (fun C => isCode (k + 1) C),
        2 ^ (Fintype.card α).choose k
      = ∑ D ∈ (powersetCard (k + 1) (univ : Finset α)).powerset.filter (fun C => isCode (k + 1) C),
          2 ^ ((Fintype.card α).choose k - (hubsAt k D).card) := by
        refine sum_congr rfl (fun D hD => ?_)
        have hcode := (mem_filter.1 hD).2
        have h0 : hubsAt k D = ∅ := by
          ext A
          simp only [notMem_empty, iff_false]
          intro hA
          rw [hubsAt, mem_filter, mem_powersetCard] at hA
          obtain ⟨⟨-, hAc⟩, h2⟩ := hA
          obtain ⟨X, hX, Y, hY, hne⟩ := one_lt_card.1 (by omega : 1 < (D.filter (fun B => A ⊆ B)).card)
          rw [mem_filter] at hX hY
          have h1 := hcode X hX.1 Y hY.1 hne
          have h3 := card_le_card (subset_inter hX.2 hY.2)
          omega
        rw [h0, card_empty, Nat.sub_zero]
    _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)

/-- **Theorem L1 for the hub-weighted sum**: 2^{C(n,k) + ⌈C(n,k+1)/n⌉} ≤ 2^{C(n,k)}·Z(n,k), i.e.
log₂ Z(n,k) ≥ ⌈C(n,k+1)/n⌉. -/
theorem zlev_lower (n k : ℕ) (hn : 1 ≤ n) :
    2 ^ (n.choose k + (n.choose (k + 1) + n - 1) / n) ≤ Zlev (Fin n) k := by
  have h1 := codes_lower n k hn
  have h2 := pow_mul_codes_le_Zlev (α := Fin n) k
  rw [Fintype.card_fin] at h2
  rw [pow_add]
  exact le_trans (Nat.mul_le_mul_left _ h1) h2


/-- Number of members of C containing Y. -/
def degC (C : Finset (Finset α)) (Y : Finset α) : ℕ := (C.filter (fun X => Y ⊆ X)).card

/-- Light families of j-sets: every member has at least three quarters of its j facets private, i.e.
4·(j − ℓ_X) ≤ j, where ℓ_X = #{x ∈ X : X − x lies in no other member}. -/
def isLight (j : ℕ) (C : Finset (Finset α)) : Prop :=
  ∀ X ∈ C, 4 * (j - (X.filter (fun x => degC C (X.erase x) = 1)).card) ≤ j

instance (j : ℕ) (C : Finset (Finset α)) : Decidable (isLight j C) := by
  unfold isLight; infer_instance

/-- Light families are closed under taking subfamilies (a private facet stays private). -/
lemma isLight_downClosed : DownClosed (fun j (C : Finset (Finset α)) => isLight j C) := by
  intro j C C' hC'C hC X hX
  have h := hC X (hC'C hX)
  have hsub : X.filter (fun x => degC C (X.erase x) = 1) ⊆ X.filter (fun x => degC C' (X.erase x) = 1) := by
    intro x hx
    rw [mem_filter] at hx ⊢
    refine ⟨hx.1, ?_⟩
    have hle : degC C' (X.erase x) ≤ degC C (X.erase x) := card_le_card (filter_subset_filter _ hC'C)
    have hpos : 1 ≤ degC C' (X.erase x) :=
      card_pos.2 ⟨X, mem_filter.2 ⟨hX, erase_subset _ _⟩⟩
    omega
  have := card_le_card hsub
  omega

/-- **Proposition U3, product bound** (integer form, k + 2 ≤ n): the relaxation for light upper levels,
Ω^{light}·2^{C(n,k)}·2^{Σ_{k+1 ≤ l ≤ n−2} C(n,l)} ≤ Zlev k · #light(L_{k+2}) · Π_{k+3 ≤ j ≤ n} Y_j^{light}. -/
theorem u3_light (k : ℕ) (hkn : k + 2 ≤ Fintype.card α) :
    omegaC α k (fun j C => isLight j C) *
        2 ^ (∑ l ∈ Ico (k + 1) (Fintype.card α - 1), (Fintype.card α).choose l) ≤
      Zlev α k * c2 α k (fun j C => isLight j C) *
        ∏ j ∈ Ico (k + 3) (Fintype.card α + 1), Yc α (fun j C => isLight j C) j :=
  relax_bound k _ isLight_downClosed hkn

/-- **Corollary U2, own form** (k = m + 1): the ∩-closed families whose upper levels j ∈ [k+2, n] lie in the classes
number at most 2·Π_{i<k} Z(n,i)·Ω^𝒞(n), i.e. #{F}·2^{Σ_{i<k}C(n,i)}·2^{C(n,k)} ≤ 2·Π_{i<k} Zlev i · omegaC. -/
theorem u2_omega (m : ℕ) (cls : ℕ → Finset (Finset α) → Prop) [∀ j C, Decidable (cls j C)] :
    ((Davis.ICFam α).filter (fun F => classOK (m + 1) cls (F.filter (fun B => m + 1 < B.card)))).card *
        2 ^ (∑ i ∈ range (m + 1), (Fintype.card α).choose i) * 2 ^ (Fintype.card α).choose (m + 1) ≤
      2 * (∏ i ∈ range (m + 1), Zlev α i) * omegaC α (m + 1) cls :=
  theoremR_restricted m (classOK (m + 1) cls)


end G2Product


