import Mathlib

/-!
# Finner's inequality for set families, and G4 (Lemma W with windows of size one)

Plain reading (results/g2_count.md Step 4′; results/second_order_containers.md G4; notes/lean_patterns.md, Finner handoff).

* `holder_two` : for a finite index set J with |J| = r ≥ 1 and nonnegative reals a_i, b_i,
    Π_J a_i + Π_J b_i ≤ Π_J (a_i^r + b_i^r)^{1/r}       (Hölder with r functions on a two-point space).
* `finner` (Finner's inequality, counting measure on subsets of a ground set G): let S_i ⊆ G (i ∈ I) be sets such that
  every element of G lies in exactly r of them, and f_i ≥ 0 functions of subsets. Then
    Σ_{D ⊆ G} Π_{i∈I} f_i(D ∩ S_i) ≤ Π_{i∈I} (Σ_{T ⊆ S_i} f_i(T)^r)^{1/r}.
* `g4` : Z(n, j) := Σ_{D ⊆ L_{j+1}} 2^{−c_j(D)}, with c_j(D) the number of j-sets lying in ≥ 2 members of D, satisfies
    Z(n, j) ≤ (1 + d′ + (2^{d′} − 1 − d′)·2^{−(j+1)})^{C(n,j)/(j+1)},   d′ = n − j.
  This is G4 of results/second_order_containers.md (Lemma W with windows of size one): the stars of the j-sets cover
  every (j+1)-set exactly j + 1 times, and the weight 2^{−c_j} is the product over stars of 1 (≤ 1 member) or 1/2.
-/

open Finset

namespace Finner

/-- Hölder's inequality with r functions on a two-point space, from weighted AM–GM. -/
theorem holder_two {ι : Type*} (J : Finset ι) (r : ℕ) (hJ : J.card = r) (hr : 0 < r)
    (a b : ι → ℝ) (ha : ∀ i ∈ J, 0 ≤ a i) (hb : ∀ i ∈ J, 0 ≤ b i) :
    ∏ i ∈ J, a i + ∏ i ∈ J, b i ≤ ∏ i ∈ J, (a i ^ r + b i ^ r) ^ ((r : ℝ)⁻¹) := by
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  set A : ι → ℝ := fun i => (a i ^ r + b i ^ r) ^ ((r : ℝ)⁻¹) with hAdef
  have hA0 : ∀ i ∈ J, 0 ≤ A i := fun i hi =>
    Real.rpow_nonneg (add_nonneg (pow_nonneg (ha i hi) r) (pow_nonneg (hb i hi) r)) _
  have hApow : ∀ i ∈ J, A i ^ r = a i ^ r + b i ^ r := fun i hi =>
    Real.rpow_inv_natCast_pow (add_nonneg (pow_nonneg (ha i hi) r) (pow_nonneg (hb i hi) r)) hr.ne'
  by_cases hz : ∃ i ∈ J, A i = 0
  · obtain ⟨i, hi, hAi⟩ := hz
    have hsum : a i ^ r + b i ^ r = 0 := by rw [← hApow i hi, hAi, zero_pow hr.ne']
    have hai : a i = 0 := by
      have := pow_nonneg (hb i hi) r
      have h2 : a i ^ r = 0 := by linarith [pow_nonneg (ha i hi) r]
      exact pow_eq_zero_iff hr.ne' |>.1 h2
    have hbi : b i = 0 := by
      have h2 : b i ^ r = 0 := by linarith [pow_nonneg (ha i hi) r, pow_nonneg (hb i hi) r]
      exact pow_eq_zero_iff hr.ne' |>.1 h2
    rw [prod_eq_zero hi hai, prod_eq_zero hi hbi, prod_eq_zero hi hAi]
    simp
  push Not at hz
  have hApos : ∀ i ∈ J, 0 < A i := fun i hi => lt_of_le_of_ne (hA0 i hi) (hz i hi).symm
  -- normalized AM–GM for each of the two products
  have amgm : ∀ c : ι → ℝ, (∀ i ∈ J, 0 ≤ c i) →
      ∏ i ∈ J, (c i / A i) ≤ ∑ i ∈ J, (r : ℝ)⁻¹ * (c i / A i) ^ r := by
    intro c hc
    have h := Real.geom_mean_le_arith_mean_weighted (s := J) (fun _ => (r : ℝ)⁻¹)
      (fun i => (c i / A i) ^ r) (fun _ _ => by positivity)
      (by rw [sum_const, hJ, nsmul_eq_mul]; field_simp)
      (fun i hi => pow_nonneg (div_nonneg (hc i hi) (hA0 i hi)) r)
    refine le_trans (le_of_eq ?_) h
    refine prod_congr rfl fun i hi => ?_
    rw [Real.pow_rpow_inv_natCast (div_nonneg (hc i hi) (hA0 i hi)) hr.ne']
  have h1 := amgm a ha
  have h2 := amgm b hb
  have hsum : ∑ i ∈ J, (r : ℝ)⁻¹ * (a i / A i) ^ r + ∑ i ∈ J, (r : ℝ)⁻¹ * (b i / A i) ^ r = 1 := by
    rw [← sum_add_distrib]
    have : ∀ i ∈ J, (r : ℝ)⁻¹ * (a i / A i) ^ r + (r : ℝ)⁻¹ * (b i / A i) ^ r = (r : ℝ)⁻¹ := by
      intro i hi
      rw [div_pow, div_pow, ← mul_add, ← add_div, ← hApow i hi, div_self (pow_ne_zero r (hz i hi)), mul_one]
    rw [sum_congr rfl this, sum_const, hJ, nsmul_eq_mul]
    field_simp
  have hprodA : 0 < ∏ i ∈ J, A i := prod_pos hApos
  have key : ∏ i ∈ J, (a i / A i) + ∏ i ∈ J, (b i / A i) ≤ 1 := by linarith
  rw [prod_div_distrib, prod_div_distrib, ← add_div, div_le_one hprodA] at key
  exact key

/-- **Finner's inequality** for nonnegative functions of the traces D ∩ S_i, when every element of the ground set G
lies in exactly r of the sets S_i. -/
theorem finner {ι X : Type*} [DecidableEq X] (I : Finset ι) (r : ℕ) (hr : 0 < r) :
    ∀ (G : Finset X) (S : ι → Finset X) (f : ι → Finset X → ℝ),
      (∀ i ∈ I, S i ⊆ G) → (∀ x ∈ G, (I.filter (fun i => x ∈ S i)).card = r) → (∀ i ∈ I, ∀ T, 0 ≤ f i T) →
      ∑ D ∈ G.powerset, ∏ i ∈ I, f i (D ∩ S i) ≤
        ∏ i ∈ I, (∑ T ∈ (S i).powerset, f i T ^ r) ^ ((r : ℝ)⁻¹) := by
  intro G
  induction G using Finset.induction_on with
  | empty =>
    intro S f hS _ hf
    have hSe : ∀ i ∈ I, S i = ∅ := fun i hi => subset_empty.1 (hS i hi)
    rw [powerset_empty, sum_singleton]
    refine le_of_eq (prod_congr rfl fun i hi => ?_)
    rw [hSe i hi, powerset_empty, sum_singleton, empty_inter,
      Real.pow_rpow_inv_natCast (hf i hi ∅) hr.ne']
  | @insert x G hx ih =>
    intro S f hS hcov hf
    set J := I.filter (fun i => x ∈ S i) with hJdef
    have hJc : J.card = r := hcov x (mem_insert_self x G)
    set S' : ι → Finset X := fun i => (S i).erase x with hS'def
    set f' : ι → Finset X → ℝ := fun i T =>
      if x ∈ S i then (f i T ^ r + f i (insert x T) ^ r) ^ ((r : ℝ)⁻¹) else f i T with hf'def
    have hS' : ∀ i ∈ I, S' i ⊆ G := by
      intro i hi z hz
      obtain ⟨hzx, hzS⟩ := mem_erase.1 hz
      rcases mem_insert.1 (hS i hi hzS) with h | h
      · exact absurd h hzx
      · exact h
    have hcov' : ∀ y ∈ G, (I.filter (fun i => y ∈ S' i)).card = r := by
      intro y hy
      have hyx : y ≠ x := fun h => hx (h ▸ hy)
      rw [← hcov y (mem_insert_of_mem hy)]
      congr 1
      ext i
      simp only [mem_filter, hS'def, mem_erase]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hyx, h.2⟩⟩
    have hf' : ∀ i ∈ I, ∀ T, 0 ≤ f' i T := by
      intro i hi T
      simp only [hf'def]
      split_ifs
      · exact Real.rpow_nonneg (add_nonneg (pow_nonneg (hf i hi _) r) (pow_nonneg (hf i hi _) r)) _
      · exact hf i hi T
    -- one step: Hölder at the element x
    have step : ∀ D ∈ G.powerset,
        ∏ i ∈ I, f i (D ∩ S i) + ∏ i ∈ I, f i (insert x D ∩ S i) ≤ ∏ i ∈ I, f' i (D ∩ S' i) := by
      intro D hD
      have hxD : x ∉ D := fun h => hx (mem_powerset.1 hD h)
      have hDS : ∀ i, D ∩ S' i = D ∩ S i := by
        intro i; ext z; simp only [mem_inter, hS'def, mem_erase]
        exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, fun hzx => hxD (hzx ▸ h.1), h.2⟩⟩
      have hins : ∀ i, x ∈ S i → insert x D ∩ S i = insert x (D ∩ S i) := by
        intro i hxi; rw [insert_inter_of_mem hxi]
      have hnins : ∀ i, x ∉ S i → insert x D ∩ S i = D ∩ S i := by
        intro i hxi; rw [insert_inter_of_notMem hxi]
      rw [← prod_filter_mul_prod_filter_not I (fun i => x ∈ S i),
        ← prod_filter_mul_prod_filter_not I (fun i => x ∈ S i) (f := fun i => f i (insert x D ∩ S i)),
        ← prod_filter_mul_prod_filter_not I (fun i => x ∈ S i) (f := fun i => f' i (D ∩ S' i))]
      have hK : ∏ i ∈ I.filter (fun i => ¬ x ∈ S i), f i (insert x D ∩ S i) =
          ∏ i ∈ I.filter (fun i => ¬ x ∈ S i), f i (D ∩ S i) :=
        prod_congr rfl fun i hi => by rw [hnins i (mem_filter.1 hi).2]
      have hK' : ∏ i ∈ I.filter (fun i => ¬ x ∈ S i), f' i (D ∩ S' i) =
          ∏ i ∈ I.filter (fun i => ¬ x ∈ S i), f i (D ∩ S i) :=
        prod_congr rfl fun i hi => by
          simp only [hf'def, if_neg (mem_filter.1 hi).2, hDS i]
      have hJ' : ∏ i ∈ J, f' i (D ∩ S' i) =
          ∏ i ∈ J, (f i (D ∩ S i) ^ r + f i (insert x D ∩ S i) ^ r) ^ ((r : ℝ)⁻¹) :=
        prod_congr rfl fun i hi => by
          simp only [hf'def, if_pos (mem_filter.1 hi).2, hDS i, hins i (mem_filter.1 hi).2]
      rw [hK, hK', ← hJdef, hJ', ← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun i hi => hf i (mem_filter.1 hi).1 _)
      exact holder_two J r hJc hr _ _ (fun i hi => hf i (mem_filter.1 hi).1 _)
        (fun i hi => hf i (mem_filter.1 hi).1 _)
    -- the norms are unchanged
    have hnorm : ∀ i ∈ I, ∑ T ∈ (S' i).powerset, f' i T ^ r = ∑ T ∈ (S i).powerset, f i T ^ r := by
      intro i hi
      by_cases hxi : x ∈ S i
      · have hsplit := sum_powerset_insert (s := (S i).erase x) (a := x) (notMem_erase x (S i))
          (f := fun T => f i T ^ r)
        rw [insert_erase hxi] at hsplit
        rw [hsplit, ← sum_add_distrib]
        refine sum_congr rfl fun T _ => ?_
        simp only [hf'def, if_pos hxi]
        rw [Real.rpow_inv_natCast_pow (add_nonneg (pow_nonneg (hf i hi _) r) (pow_nonneg (hf i hi _) r)) hr.ne']
      · have hSe : S' i = S i := erase_eq_of_notMem hxi
        rw [hSe]
        refine sum_congr rfl fun T _ => ?_
        simp only [hf'def, if_neg hxi]
    calc ∑ D ∈ (insert x G).powerset, ∏ i ∈ I, f i (D ∩ S i)
        = ∑ D ∈ G.powerset, (∏ i ∈ I, f i (D ∩ S i) + ∏ i ∈ I, f i (insert x D ∩ S i)) := by
          rw [sum_powerset_insert hx, ← sum_add_distrib]
      _ ≤ ∑ D ∈ G.powerset, ∏ i ∈ I, f' i (D ∩ S' i) := sum_le_sum step
      _ ≤ ∏ i ∈ I, (∑ T ∈ (S' i).powerset, f' i T ^ r) ^ ((r : ℝ)⁻¹) := ih S' f' hS' hcov' hf'
      _ = ∏ i ∈ I, (∑ T ∈ (S i).powerset, f i T ^ r) ^ ((r : ℝ)⁻¹) :=
          prod_congr rfl fun i hi => by rw [hnorm i hi]

section G4

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- j-sets lying in at least two members of D (the same as `G2Product.hubsAt`). -/
def hubs (j : ℕ) (D : Finset (Finset α)) : Finset (Finset α) :=
  (powersetCard j (univ : Finset α)).filter (fun A => 2 ≤ (D.filter (fun B => A ⊆ B)).card)

variable (α) in
/-- Z(n, j) = Σ_{D ⊆ L_{j+1}} 2^{−c_j(D)}. -/
noncomputable def Zr (j : ℕ) : ℝ :=
  ∑ D ∈ (powersetCard (j + 1) (univ : Finset α)).powerset, (1 / 2 : ℝ) ^ (hubs j D).card

/-- The star of a j-set W inside L_{j+1} has n − j elements. -/
lemma card_star {j : ℕ} {W : Finset α} (hW : W.card = j) :
    ((powersetCard (j + 1) (univ : Finset α)).filter (fun X => W ⊆ X)).card = Fintype.card α - j := by
  have heq : (powersetCard (j + 1) (univ : Finset α)).filter (fun X => W ⊆ X) =
      (univ \ W).image (fun y => insert y W) := by
    ext X
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and, mem_image, mem_sdiff, mem_univ]
    constructor
    · rintro ⟨hX, hWX⟩
      have h1 : (X \ W).card = 1 := by rw [card_sdiff_of_subset hWX, hX, hW]; omega
      obtain ⟨y, hy⟩ := card_eq_one.1 h1
      have hyX : y ∈ X \ W := hy ▸ mem_singleton_self y
      refine ⟨y, (mem_sdiff.1 hyX).2, ?_⟩
      ext z
      simp only [mem_insert]
      constructor
      · rintro (rfl | hz)
        · exact (mem_sdiff.1 hyX).1
        · exact hWX hz
      · intro hz
        by_cases hzW : z ∈ W
        · exact Or.inr hzW
        · left; have : z ∈ X \ W := mem_sdiff.2 ⟨hz, hzW⟩; rw [hy] at this; exact mem_singleton.1 this
    · rintro ⟨y, hyW, rfl⟩
      exact ⟨by rw [card_insert_of_notMem hyW, hW], subset_insert _ _⟩
  rw [heq, card_image_of_injOn, card_sdiff_of_subset (subset_univ _), card_univ, hW]
  intro y hy z hz hyz
  simp only [coe_sdiff, coe_univ, Set.mem_diff, Set.mem_univ, true_and, mem_coe] at hy hz
  have hyz' : insert y W = insert z W := hyz
  have : y ∈ insert z W := hyz' ▸ mem_insert_self y W
  rcases mem_insert.1 this with h | h
  · exact h
  · exact absurd h hy

/-- Subsets of size ≤ 1 of S number 1 + |S|. -/
lemma card_small_subsets {β : Type*} [DecidableEq β] (S : Finset β) :
    (S.powerset.filter (fun T => T.card ≤ 1)).card = 1 + S.card := by
  have heq : S.powerset.filter (fun T => T.card ≤ 1) = insert ∅ (S.map ⟨fun a => {a}, singleton_injective⟩) := by
    ext T
    simp only [mem_filter, mem_powerset, mem_insert, mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hTS, hT⟩
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hT with h | h
      · exact Or.inl (card_eq_zero.1 h)
      · obtain ⟨a, rfl⟩ := card_eq_one.1 h
        exact Or.inr ⟨a, hTS (mem_singleton_self a), rfl⟩
    · rintro (rfl | ⟨a, ha, rfl⟩)
      · exact ⟨empty_subset _, by simp⟩
      · exact ⟨singleton_subset_iff.2 ha, by simp⟩
  rw [heq, card_insert_of_notMem, card_map, add_comm]
  simp only [mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
  intro a _ h
  exact singleton_ne_empty a h

/-- **G4** (Lemma W with windows of size one; Finner's inequality over the stars of the j-sets). -/
theorem g4 (j : ℕ) :
    Zr α j ≤ ((1 : ℝ) + (Fintype.card α - j : ℕ) +
      ((2 : ℝ) ^ (Fintype.card α - j) - 1 - (Fintype.card α - j : ℕ)) * (1 / 2) ^ (j + 1)) ^
        (((Fintype.card α).choose j : ℝ) / (j + 1)) := by
  set n := Fintype.card α with hn
  set d := n - j with hd
  set G := powersetCard (j + 1) (univ : Finset α) with hG
  set I := powersetCard j (univ : Finset α) with hI
  set S : Finset α → Finset (Finset α) := fun W => G.filter (fun X => W ⊆ X) with hSdef
  set f : Finset α → Finset (Finset α) → ℝ := fun _ T => if T.card ≤ 1 then 1 else 1 / 2 with hfdef
  have hfin := Finner.finner I (j + 1) (Nat.succ_pos j) G S f
    (fun W _ => filter_subset _ _)
    (by
      intro X hX
      have hXc : X.card = j + 1 := (mem_powersetCard.1 hX).2
      have : I.filter (fun W => X ∈ S W) = powersetCard j X := by
        ext W
        simp only [hI, hSdef, mem_filter, mem_powersetCard, subset_univ, true_and]
        exact ⟨fun h => ⟨h.2.2, h.1⟩, fun h => ⟨h.2, hX, h.1⟩⟩
      rw [this, card_powersetCard, hXc, Nat.choose_succ_self_right])
    (fun _ _ T => by simp only [hfdef]; split_ifs <;> norm_num)
  -- left side
  have hL : ∑ D ∈ G.powerset, ∏ W ∈ I, f W (D ∩ S W) = Zr α j := by
    refine sum_congr rfl fun D hD => ?_
    have hDG : D ⊆ G := mem_powerset.1 hD
    have hint : ∀ W, D ∩ S W = D.filter (fun B => W ⊆ B) := by
      intro W; ext B; simp only [mem_inter, hSdef, mem_filter]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hDG h.1, h.2⟩⟩
    simp only [hfdef, hint]
    rw [prod_ite, prod_const_one, one_mul, prod_const]
    congr 1
    simp only [hubs, ← hI]
    congr 1
    ext W
    simp only [mem_filter, not_le]
    exact and_congr_right (fun _ => by omega)
  -- right side: each factor is the same constant
  have hfac : ∀ W ∈ I, ∑ T ∈ (S W).powerset, f W T ^ (j + 1) =
      (1 : ℝ) + d + ((2 : ℝ) ^ d - 1 - d) * (1 / 2) ^ (j + 1) := by
    intro W hW
    have hWc : W.card = j := (mem_powersetCard.1 hW).2
    have hSc : (S W).card = d := card_star hWc
    have hsplit := sum_filter_add_sum_filter_not (S W).powerset (fun T => T.card ≤ 1) (fun T => f W T ^ (j + 1))
    have h1 : ∑ T ∈ (S W).powerset.filter (fun T => T.card ≤ 1), f W T ^ (j + 1) =
        ((S W).powerset.filter (fun T => T.card ≤ 1)).card := by
      rw [sum_congr rfl (fun T hT => show f W T ^ (j + 1) = (1 : ℝ) by
          simp only [hfdef, if_pos (mem_filter.1 hT).2, one_pow]), sum_const, nsmul_eq_mul, mul_one]
    have h2 : ∑ T ∈ (S W).powerset.filter (fun T => ¬ T.card ≤ 1), f W T ^ (j + 1) =
        ((S W).powerset.filter (fun T => ¬ T.card ≤ 1)).card * (1 / 2) ^ (j + 1) := by
      rw [sum_congr rfl (fun T hT => show f W T ^ (j + 1) = (1 / 2 : ℝ) ^ (j + 1) by
          simp only [hfdef, if_neg (mem_filter.1 hT).2]), sum_const, nsmul_eq_mul]
    have hcnt := card_filter_add_card_filter_not (s := (S W).powerset) (fun T => T.card ≤ 1)
    rw [card_powerset, hSc] at hcnt
    have hsm := card_small_subsets (S W)
    rw [hSc] at hsm
    rw [← hsplit, h1, h2, hsm]
    have hnot : (((S W).powerset.filter (fun T => ¬ T.card ≤ 1)).card : ℝ) = (2 : ℝ) ^ d - 1 - d := by
      have : ((S W).powerset.filter (fun T => ¬ T.card ≤ 1)).card = 2 ^ d - (1 + d) := by omega
      rw [this, Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_add]
      push_cast; ring
    rw [hnot]
    push_cast; ring
  have hB : 0 ≤ (1 : ℝ) + d + ((2 : ℝ) ^ d - 1 - d) * (1 / 2) ^ (j + 1) := by
    have h2d : (1 : ℝ) + d ≤ 2 ^ d := by
      have h' : 1 + d ≤ 2 ^ d := by have := Nat.lt_two_pow_self (n := d); omega
      exact_mod_cast h'
    have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ d - 1 - d := by linarith
    exact add_nonneg (by positivity) (mul_nonneg hnn (by positivity))
  rw [hL, prod_congr rfl (fun W hW => by rw [hfac W hW]), prod_const, card_powersetCard, card_univ,
    ← hn] at hfin
  rw [← Real.rpow_natCast, ← Real.rpow_mul hB] at hfin
  refine le_trans hfin (le_of_eq ?_)
  congr 1
  push_cast
  field_simp

end G4


end Finner

