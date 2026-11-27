import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Group.Action.Pointwise.Finset
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Combinatorics.Pigeonhole

/-! # T1 closure systems, part: Basic

Definitions, Burnside, Lemmas 1–3, the core slicing lemmas, Theorems I and I″.

Split from the single file Research/T1Closure.lean on 2026-11-14 (scripts/split_t1closure.py); the parts form a linear import chain, and Research/T1Closure.lean keeps the theorem index. -/

open Finset

namespace Davis

section defs
variable {α : Type*} [DecidableEq α]

/-- A family of finite sets closed under pairwise intersection. -/
def InterClosed (F : Finset (Finset α)) : Prop := ∀ X ∈ F, ∀ Y ∈ F, X ∩ Y ∈ F

instance (F : Finset (Finset α)) : Decidable (InterClosed F) := by
  unfold InterClosed; infer_instance

variable [Fintype α]

/-- T1 closure system: ∩-closed, contains `univ`, `∅` and all singletons. -/
def IsT1 (F : Finset (Finset α)) : Prop :=
  InterClosed F ∧ (univ : Finset α) ∈ F ∧ (∅ : Finset α) ∈ F ∧ ∀ i : α, ({i} : Finset α) ∈ F

instance (F : Finset (Finset α)) : Decidable (IsT1 F) := by
  unfold IsT1; infer_instance

variable (α) in
def ICFam : Finset (Finset (Finset α)) := univ.filter InterClosed

variable (α) in
def T1Fam : Finset (Finset (Finset α)) := univ.filter IsT1

variable (α) in
def MooreFam : Finset (Finset (Finset α)) := univ.filter (fun F => InterClosed F ∧ (univ : Finset α) ∈ F)

end defs

def N (n : ℕ) : ℕ := (ICFam (Fin n)).card
def L (n : ℕ) : ℕ := (T1Fam (Fin n)).card
def M (n : ℕ) : ℕ := (MooreFam (Fin n)).card


/-! ## Basic lemmas -/

section lemmas
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

lemma interClosed_filter {F : Finset (Finset α)} (hF : InterClosed F) (p : Finset α → Prop)
    [DecidablePred p] (hp : ∀ X Y, p X → p Y → p (X ∩ Y)) : InterClosed (F.filter p) := by
  intro X hX Y hY
  rw [mem_filter] at hX hY ⊢
  exact ⟨hF X hX.1 Y hY.1, hp X Y hX.2 hY.2⟩

/-- Transport: if `f` is injective on sets satisfying `S` and turns intersections into
intersections, then `G ↦ G.image f` injects ∩-closed families of `S`-sets into ∩-closed families
of `β`. -/
lemma card_filter_le_of_inj [Fintype α] [Fintype β] (S : Finset α → Prop) [DecidablePred S]
    (f : Finset α → Finset β) (hinj : ∀ X Y, S X → S Y → f X = f Y → X = Y)
    (hinter : ∀ X Y, S X → S Y → f (X ∩ Y) = f X ∩ f Y) :
    ((ICFam α).filter (fun G => ∀ X ∈ G, S X)).card ≤ (ICFam β).card := by
  refine card_le_card_of_injOn (fun G => G.image f) ?_ ?_
  · intro G hG
    have hG : InterClosed G ∧ ∀ X ∈ G, S X := by simpa [ICFam] using hG
    rw [mem_coe]
    simp only [ICFam, mem_filter, mem_univ, true_and]
    intro U hU V hV
    obtain ⟨X, hX, rfl⟩ := mem_image.1 hU
    obtain ⟨Y, hY, rfl⟩ := mem_image.1 hV
    rw [← hinter X Y (hG.2 X hX) (hG.2 Y hY)]
    exact mem_image_of_mem f (hG.1 X hX Y hY)
  · intro G hG G' hG' h
    have hG : InterClosed G ∧ ∀ X ∈ G, S X := by simpa [ICFam] using hG
    have hG' : InterClosed G' ∧ ∀ X ∈ G', S X := by simpa [ICFam] using hG'
    simp only at h
    ext X
    constructor
    · intro hX
      have : f X ∈ G'.image f := h ▸ mem_image_of_mem f hX
      obtain ⟨X', hX', hfX⟩ := mem_image.1 this
      rwa [← hinj X' X (hG'.2 X' hX') (hG.2 X hX) hfX]
    · intro hX
      have : f X ∈ G.image f := h.symm ▸ mem_image_of_mem f hX
      obtain ⟨X', hX', hfX⟩ := mem_image.1 this
      rwa [← hinj X' X (hG.2 X' hX') (hG'.2 X hX) hfX]

lemma subtype_inter' (p : α → Prop) [DecidablePred p] (X Y : Finset α) :
    (X ∩ Y).subtype p = X.subtype p ∩ Y.subtype p := by
  ext x; simp

/-- ∩-closed families all of whose members meet `T` in the same set `T₀` are at most
`N (|α| - |T|)` in number (they are determined by the traces outside `T`). -/
lemma card_restrict_le [Fintype α] (T T₀ : Finset α) :
    ((ICFam α).filter (fun G => ∀ X ∈ G, X ∩ T = T₀)).card ≤ N (Fintype.card α - T.card) := by
  have hcard : Fintype.card {x // x ∉ T} = Fintype.card α - T.card := by
    rw [Fintype.card_subtype, filter_not, card_sdiff_of_subset (subset_univ _)]
    · rw [filter_mem_eq_inter, univ_inter, card_univ]
  let e : {x // x ∉ T} ≃ Fin (Fintype.card α - T.card) := Fintype.equivFinOfCardEq hcard
  unfold N
  refine card_filter_le_of_inj (fun X => X ∩ T = T₀)
    (fun X => (X.subtype (· ∉ T)).map e.toEmbedding) ?_ ?_
  · intro X Y hX hY hXY
    have h1 : X.subtype (· ∉ T) = Y.subtype (· ∉ T) := (map_injective _) hXY
    have h2 := congrArg (Finset.map (Function.Embedding.subtype (· ∉ T))) h1
    rw [subtype_map, subtype_map] at h2
    ext x
    by_cases hx : x ∈ T
    · have hX' : x ∈ X ↔ x ∈ T₀ := by rw [← hX]; simp [hx]
      have hY' : x ∈ Y ↔ x ∈ T₀ := by rw [← hY]; simp [hx]
      rw [hX', hY']
    · have := congrArg (x ∈ ·) h2
      simpa [hx] using this
  · intro X Y _ _
    rw [subtype_inter', map_inter]

end lemmas

/-! ## Lemma 2: fixed points of a non-identity permutation -/

section fixed
open Pointwise
variable {α : Type*} [DecidableEq α] [Fintype α]

omit [Fintype α] in
lemma mem_iff_inv_smul_mem {σ : Equiv.Perm α} {G : Finset (Finset α)} (hG : σ • G = G)
    (X : Finset α) : X ∈ G ↔ σ⁻¹ • X ∈ G := by
  conv_lhs => rw [← hG]
  exact (inv_smul_mem_iff).symm

/-- **Lemma 2.** If `σ a ≠ a`, the number of `σ`-invariant ∩-closed families on `α` is at most
`N (|α| - 1) * N (|α| - 2)`. -/
theorem card_fixed_le (σ : Equiv.Perm α) (a : α) (ha : σ a ≠ a) :
    ((ICFam α).filter (fun F => σ • F = F)).card ≤
      N (Fintype.card α - 1) * N (Fintype.card α - 2) := by
  set b := σ a with hb
  have hab : a ≠ b := Ne.symm ha
  let P1 := (ICFam α).filter (fun G => ∀ X ∈ G, X ∩ {a} = ∅)
  let P2 := (ICFam α).filter (fun G => ∀ X ∈ G, X ∩ {a, b} = {a, b})
  have hP1 : P1.card ≤ N (Fintype.card α - 1) := by
    simpa using card_restrict_le ({a} : Finset α) ∅
  have hP2 : P2.card ≤ N (Fintype.card α - 2) := by
    have := card_restrict_le ({a, b} : Finset α) {a, b}
    rwa [card_pair hab] at this
  calc ((ICFam α).filter (fun F => σ • F = F)).card ≤ (P1 ×ˢ P2).card := by
        refine card_le_card_of_injOn
          (fun F => (F.filter (fun X => a ∉ X), F.filter (fun X => a ∈ X ∧ b ∈ X))) ?_ ?_
        · intro F hF
          have hF : InterClosed F ∧ σ • F = F := by simpa [ICFam] using hF
          rw [mem_coe, mem_product]
          constructor
          · simp only [P1, ICFam, mem_filter, mem_univ, true_and]
            refine ⟨interClosed_filter hF.1 _ ?_, ?_⟩
            · intro X Y hX _ h; exact hX (mem_inter.1 h).1
            · intro X hX
              try rw [mem_filter] at hX
              ext x; simp only [mem_inter, mem_singleton, notMem_empty, iff_false, not_and]
              rintro hx rfl; exact hX.2 hx
          · simp only [P2, ICFam, mem_filter, mem_univ, true_and]
            refine ⟨interClosed_filter hF.1 _ ?_, ?_⟩
            · intro X Y hX hY
              exact ⟨mem_inter.2 ⟨hX.1, hY.1⟩, mem_inter.2 ⟨hX.2, hY.2⟩⟩
            · intro X hX
              try rw [mem_filter] at hX
              exact inter_eq_right.2 (insert_subset hX.2.1 (singleton_subset_iff.2 hX.2.2))
        · intro F hF F' hF' h
          have hF : InterClosed F ∧ σ • F = F := by simpa [ICFam] using hF
          have hF' : InterClosed F' ∧ σ • F' = F' := by simpa [ICFam] using hF'
          simp only [Prod.mk.injEq] at h
          obtain ⟨h1, h2⟩ := h
          ext X
          by_cases haX : a ∈ X
          · by_cases hbX : b ∈ X
            · have := congrArg (X ∈ ·) h2
              simpa [haX, hbX] using this
            · rw [mem_iff_inv_smul_mem hF.2 X, mem_iff_inv_smul_mem hF'.2 X]
              have hna : a ∉ σ⁻¹ • X := by
                rw [mem_inv_smul_finset_iff, Equiv.Perm.smul_def]; exact hbX
              have := congrArg ((σ⁻¹ • X) ∈ ·) h1
              simpa [hna] using this
          · have := congrArg (X ∈ ·) h1
            simpa [haX] using this
    _ = P1.card * P2.card := card_product _ _
    _ ≤ _ := Nat.mul_le_mul hP1 hP2

end fixed

/-! ## Burnside: the orbit count `a n` -/

section burnside
open Pointwise
variable {α : Type*} [DecidableEq α] [Fintype α]

lemma isT1_smul (σ : Equiv.Perm α) {F : Finset (Finset α)} (hF : IsT1 F) : IsT1 (σ • F) := by
  obtain ⟨hi, hu, he, hs⟩ := hF
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro U hU V hV
    rw [← inv_smul_mem_iff] at hU hV ⊢
    rw [smul_finset_inter]
    exact hi _ hU _ hV
  · rw [← inv_smul_mem_iff, smul_finset_univ]; exact hu
  · rw [← inv_smul_mem_iff, smul_finset_empty]; exact he
  · intro i; rw [← inv_smul_mem_iff, smul_finset_singleton]; exact hs _

variable (α) in
/-- T1 closure systems on `α` as a sub-`MulAction` of `Equiv.Perm α` acting on families. -/
def t1Sub : SubMulAction (Equiv.Perm α) (Finset (Finset α)) where
  carrier := {F | IsT1 F}
  smul_mem' σ _ hF := isT1_smul σ hF

lemma card_fixedBy_t1 (σ : Equiv.Perm α) :
    Nat.card (MulAction.fixedBy (t1Sub α) σ) = ((T1Fam α).filter (fun F => σ • F = F)).card := by
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_congr
    { toFun := fun x => ⟨x.1.1, ?_⟩
      invFun := fun y => ⟨⟨y.1, ?_⟩, ?_⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl }
  · have h1 : IsT1 x.1.1 := x.1.2
    have h2 : σ • x.1 = x.1 := MulAction.mem_fixedBy.1 x.2
    have h3 : σ • x.1.1 = x.1.1 := by
      have := congrArg Subtype.val h2
      rwa [SubMulAction.val_smul] at this
    simp [T1Fam, h1, h3]
  · have := y.2; simp only [T1Fam, mem_filter, mem_univ, true_and] at this; exact this.1
  · have hy := y.2; simp only [T1Fam, mem_filter, mem_univ, true_and] at hy
    rw [MulAction.mem_fixedBy]; apply Subtype.ext
    rw [SubMulAction.val_smul]; exact hy.2

/-- `a n` = number of `S_n`-orbits of T1 closure systems on `Fin n` (OEIS A235604). -/
noncomputable def a (n : ℕ) : ℕ := Nat.card (MulAction.orbitRel.Quotient (Equiv.Perm (Fin n)) (t1Sub (Fin n)))

/-- Burnside's lemma for T1 closure systems. -/
theorem sum_fixed_eq (n : ℕ) :
    ∑ σ : Equiv.Perm (Fin n), ((T1Fam (Fin n)).filter (fun F => σ • F = F)).card
      = a n * n.factorial := by
  classical
  have h := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (Equiv.Perm (Fin n))
    (t1Sub (Fin n))
  simp only [← Nat.card_eq_fintype_card] at h
  rw [Nat.card_eq_fintype_card (α := Equiv.Perm (Fin n)), Fintype.card_perm, Fintype.card_fin] at h
  have ha : a n = Nat.card (Quotient (MulAction.orbitRel (Equiv.Perm (Fin n)) (t1Sub (Fin n)))) :=
    rfl
  rw [ha, ← h]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [card_fixedBy_t1]

theorem L_le_fact_mul_a (n : ℕ) : L n ≤ n.factorial * a n := by
  rw [mul_comm, ← sum_fixed_eq]
  have h1 : ((T1Fam (Fin n)).filter (fun F => (1 : Equiv.Perm (Fin n)) • F = F)).card = L n := by
    simp [L]
  rw [← h1]
  exact Finset.single_le_sum (f := fun σ : Equiv.Perm (Fin n) =>
    ((T1Fam (Fin n)).filter (fun F => σ • F = F)).card) (fun _ _ => Nat.zero_le _) (mem_univ 1)

theorem fact_mul_a_le (n : ℕ) :
    n.factorial * a n ≤ L n + (n.factorial - 1) * (N (n - 1) * N (n - 2)) := by
  rw [mul_comm, ← sum_fixed_eq, ← Finset.add_sum_erase _ _ (mem_univ (1 : Equiv.Perm (Fin n)))]
  have h1 : ((T1Fam (Fin n)).filter (fun F => (1 : Equiv.Perm (Fin n)) • F = F)).card = L n := by
    simp [L]
  rw [h1]
  refine Nat.add_le_add_left ?_ _
  have hcard : (univ.erase (1 : Equiv.Perm (Fin n))).card = n.factorial - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← hcard, ← smul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun σ hσ => ?_
  have hne : σ ≠ 1 := ne_of_mem_erase hσ
  obtain ⟨x, hx⟩ : ∃ x, σ x ≠ x := by
    by_contra h; push Not at h; exact hne (Equiv.ext h)
  calc ((T1Fam (Fin n)).filter (fun F => σ • F = F)).card
      ≤ ((ICFam (Fin n)).filter (fun F => σ • F = F)).card := by
        apply card_le_card
        intro F hF
        simp only [T1Fam, ICFam, mem_filter, mem_univ, true_and] at hF ⊢
        exact ⟨hF.1.1, hF.2⟩
    _ ≤ N (Fintype.card (Fin n) - 1) * N (Fintype.card (Fin n) - 2) := card_fixed_le σ x hx
    _ = N (n - 1) * N (n - 2) := by rw [Fintype.card_fin]

end burnside

/-! ## Lemma 1: lower bound -/

section lower
variable {α : Type*} [DecidableEq α] [Fintype α]

/-- `{X : |X| < k} ∪ A ∪ {univ}`. -/
def lowFam (k : ℕ) (A : Finset (Finset α)) : Finset (Finset α) :=
  univ.filter (fun X : Finset α => X.card < k) ∪ A ∪ {univ}

lemma mem_lowFam {k : ℕ} {A : Finset (Finset α)} {X : Finset α} :
    X ∈ lowFam k A ↔ X.card < k ∨ X ∈ A ∨ X = univ := by
  simp only [lowFam, mem_union, mem_filter, mem_univ, true_and, mem_singleton]
  tauto

lemma isT1_lowFam {k : ℕ} (hk2 : 2 ≤ k) {A : Finset (Finset α)} (hA : ∀ X ∈ A, X.card = k) :
    IsT1 (lowFam k A) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X hX Y hY
    rw [mem_lowFam] at hX hY ⊢
    rcases hX with hX | hX | rfl
    · exact Or.inl ((card_le_card inter_subset_left).trans_lt hX)
    · rcases hY with hY | hY | rfl
      · exact Or.inl ((card_le_card inter_subset_right).trans_lt hY)
      · by_cases hXY : X = Y
        · subst hXY; rw [inter_self]; exact Or.inr (Or.inl hX)
        · left
          rw [← hA X hX]
          refine card_lt_card (ssubset_of_subset_of_ne inter_subset_left ?_)
          intro h
          have hsub : X ⊆ Y := inter_eq_left.1 h
          exact hXY (eq_of_subset_of_card_le hsub (by rw [hA X hX, hA Y hY]))
      · rw [inter_univ]; exact Or.inr (Or.inl hX)
    · rw [univ_inter]; exact hY
  · rw [mem_lowFam]; exact Or.inr (Or.inr rfl)
  · rw [mem_lowFam]; left; simp; omega
  · intro i; rw [mem_lowFam]; left; simp; omega

/-- **Lemma 1.** For `2 ≤ k < n`, there are at least `2 ^ (n choose k)` T1 closure systems
on `Fin n`. -/
theorem two_pow_choose_le_L (n k : ℕ) (hk2 : 2 ≤ k) (hkn : k < n) : 2 ^ n.choose k ≤ L n := by
  have hc : ((powersetCard k (univ : Finset (Fin n))).powerset).card = 2 ^ n.choose k := by
    rw [card_powerset, card_powersetCard, card_univ, Fintype.card_fin]
  rw [← hc, L]
  have key : ∀ A ∈ (powersetCard k (univ : Finset (Fin n))).powerset, ∀ X ∈ A, X.card = k :=
    fun A hA X hX => (mem_powersetCard.1 (mem_powerset.1 hA hX)).2
  have recover : ∀ A ∈ (powersetCard k (univ : Finset (Fin n))).powerset,
      (lowFam k A).filter (fun X => X.card = k) = A := by
    intro A hA
    ext X
    rw [mem_filter, mem_lowFam]
    constructor
    · rintro ⟨hX | hX | rfl, hc⟩
      · omega
      · exact hX
      · rw [card_univ, Fintype.card_fin] at hc; omega
    · intro hX; exact ⟨Or.inr (Or.inl hX), key A hA X hX⟩
  refine card_le_card_of_injOn (lowFam k) ?_ ?_
  · intro A hA
    simp only [T1Fam, mem_coe, mem_filter, mem_univ, true_and]
    exact isT1_lowFam hk2 (key A hA)
  · intro A hA B hB h
    rw [← recover A hA, ← recover B hB]
    rw [h]

end lower

/-! ## Lemma 3: Moore families that are not T1 are rare -/

section moore
variable {α : Type*} [DecidableEq α] [Fintype α]

/-- ∩-closed families in which every member containing `a` also contains `b` (`a ≠ b`) number
at most `N (|α| - 1) * N (|α| - 2)`. -/
lemma card_dep_le (a b : α) (hab : a ≠ b) :
    ((ICFam α).filter (fun G => ∀ X ∈ G, a ∈ X → b ∈ X)).card ≤
      N (Fintype.card α - 1) * N (Fintype.card α - 2) := by
  let P1 := (ICFam α).filter (fun G => ∀ X ∈ G, X ∩ {a} = ∅)
  let P2 := (ICFam α).filter (fun G => ∀ X ∈ G, X ∩ {a, b} = {a, b})
  have hP1 : P1.card ≤ N (Fintype.card α - 1) := by
    simpa using card_restrict_le ({a} : Finset α) ∅
  have hP2 : P2.card ≤ N (Fintype.card α - 2) := by
    have := card_restrict_le ({a, b} : Finset α) {a, b}
    rwa [card_pair hab] at this
  calc _ ≤ (P1 ×ˢ P2).card := by
        refine card_le_card_of_injOn
          (fun F => (F.filter (fun X => a ∉ X), F.filter (fun X => a ∈ X))) ?_ ?_
        · intro F hF
          have hF : InterClosed F ∧ ∀ X ∈ F, a ∈ X → b ∈ X := by simpa [ICFam] using hF
          rw [mem_coe, mem_product]
          constructor
          · simp only [P1, ICFam, mem_filter, mem_univ, true_and]
            refine ⟨interClosed_filter hF.1 _ ?_, ?_⟩
            · intro X Y hX _ h; exact hX (mem_inter.1 h).1
            · intro X hX
              try rw [mem_filter] at hX
              ext x; simp only [mem_inter, mem_singleton, notMem_empty, iff_false, not_and]
              rintro hx rfl; exact hX.2 hx
          · simp only [P2, ICFam, mem_filter, mem_univ, true_and]
            refine ⟨interClosed_filter hF.1 _ ?_, ?_⟩
            · intro X Y hX hY; exact mem_inter.2 ⟨hX, hY⟩
            · intro X hX
              try rw [mem_filter] at hX
              exact inter_eq_right.2
                (insert_subset hX.2 (singleton_subset_iff.2 (hF.2 X hX.1 hX.2)))
        · intro F _ G _ h
          simp only [Prod.mk.injEq] at h
          obtain ⟨h1, h2⟩ := h
          ext X
          by_cases haX : a ∈ X
          · have := congrArg (X ∈ ·) h2; simpa [haX] using this
          · have := congrArg (X ∈ ·) h1; simpa [haX] using this
    _ = P1.card * P2.card := card_product _ _
    _ ≤ _ := Nat.mul_le_mul hP1 hP2

/-- In a Moore family, the intersection of any subfamily is a member. -/
lemma inf_mem_of_interClosed {F : Finset (Finset α)} (hF : InterClosed F)
    (hu : (univ : Finset α) ∈ F) (S : Finset (Finset α)) (hS : S ⊆ F) : S.inf id ∈ F := by
  refine Finset.inf_induction (p := (· ∈ F)) ?_ ?_ ?_
  · exact hu
  · intro X hX Y hY; exact hF X hX Y hY
  · intro X hX; exact hS hX

/-- A Moore family on a set with ≥ 2 points that is not T1 has points `x ≠ y` such that every
member containing `x` contains `y`. -/
lemma exists_dep_of_not_t1 (h2 : 2 ≤ Fintype.card α) {F : Finset (Finset α)} (hF : InterClosed F)
    (hu : (univ : Finset α) ∈ F) (hn : ¬ IsT1 F) :
    ∃ x y : α, x ≠ y ∧ ∀ X ∈ F, x ∈ X → y ∈ X := by
  have hsing : ∃ x : α, ({x} : Finset α) ∉ F := by
    by_contra hall
    push Not at hall
    apply hn
    refine ⟨hF, hu, ?_, hall⟩
    obtain ⟨p, q, hpq⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card α)
    have := hF _ (hall p) _ (hall q)
    rwa [singleton_inter_of_notMem (by simpa using hpq)] at this
  obtain ⟨x, hx⟩ := hsing
  set S := F.filter (fun X => x ∈ X) with hSdef
  have hcmem : S.inf id ∈ F := inf_mem_of_interClosed hF hu S (filter_subset _ _)
  have hxc : x ∈ S.inf id := by
    refine Finset.inf_induction (p := (x ∈ ·)) (mem_univ x) ?_ ?_
    · intro X hX Y hY; exact mem_inter.2 ⟨hX, hY⟩
    · intro X hX; exact (mem_filter.1 hX).2
  have hne : S.inf id ≠ {x} := fun h => hx (h ▸ hcmem)
  obtain ⟨y, hyc, hyx⟩ : ∃ y ∈ S.inf id, y ≠ x := by
    by_contra hall
    push Not at hall
    exact hne (eq_singleton_iff_unique_mem.2 ⟨hxc, hall⟩)
  refine ⟨x, y, Ne.symm hyx, fun X hX hxX => ?_⟩
  have hle : S.inf id ⊆ X := Finset.inf_le (f := id) (mem_filter.2 ⟨hX, hxX⟩)
  exact hle hyc

/-- **Lemma 3.** For `n ≥ 2`, `M n ≤ L n + n (n - 1) N (n - 1) N (n - 2)`. -/
theorem M_le (n : ℕ) (hn : 2 ≤ n) : M n ≤ L n + n * (n - 1) * (N (n - 1) * N (n - 2)) := by
  let B : Fin n × Fin n → Finset (Finset (Finset (Fin n))) := fun p =>
    (ICFam (Fin n)).filter (fun G => ∀ X ∈ G, p.1 ∈ X → p.2 ∈ X)
  have hsub : MooreFam (Fin n) ⊆ T1Fam (Fin n) ∪ (univ : Finset (Fin n)).offDiag.biUnion B := by
    intro F hF
    simp only [MooreFam, mem_filter, mem_univ, true_and] at hF
    by_cases ht : IsT1 F
    · exact mem_union_left _ (by simp [T1Fam, ht])
    · apply mem_union_right
      obtain ⟨x, y, hxy, hdep⟩ :=
        exists_dep_of_not_t1 (by rw [Fintype.card_fin]; exact hn) hF.1 hF.2 ht
      rw [mem_biUnion]
      exact ⟨(x, y), by simp [hxy], by simp only [B, ICFam, mem_filter, mem_univ, true_and]; exact ⟨hF.1, hdep⟩⟩
  calc M n ≤ (T1Fam (Fin n) ∪ (univ : Finset (Fin n)).offDiag.biUnion B).card :=
        card_le_card hsub
    _ ≤ L n + ((univ : Finset (Fin n)).offDiag.biUnion B).card := card_union_le _ _
    _ ≤ L n + ∑ p ∈ (univ : Finset (Fin n)).offDiag, (B p).card :=
        Nat.add_le_add_left card_biUnion_le _
    _ ≤ L n + (univ : Finset (Fin n)).offDiag.card * (N (n - 1) * N (n - 2)) := by
        refine Nat.add_le_add_left ?_ _
        rw [← smul_eq_mul]
        refine Finset.sum_le_card_nsmul _ _ _ fun p hp => ?_
        have hp' : p.1 ≠ p.2 := (mem_offDiag.1 hp).2.2
        have := card_dep_le p.1 p.2 hp'
        rwa [Fintype.card_fin] at this
    _ = L n + n * (n - 1) * (N (n - 1) * N (n - 2)) := by
        rw [offDiag_card, card_univ, Fintype.card_fin, Nat.mul_sub_one]

end moore


/-! ## Axiom check -/

/-! ## Avenue D: near-full T1 closure systems and rooted families

Plain-language reading:
* `Rooted G` : every member `C` of `G` has a point `x ∈ C` such that every `D` with `x ∈ D ⊆ C` is in `G`.
* `missingCompl F` : the complements of the sets that are *not* in `F`.
* `isT1_iff_rooted` : `F` is a T1 closure system iff `missingCompl F` is rooted and all its members have
  size between `1` and `|α| - 2` (natural-number subtraction; for `|α| ≤ 1` the bound forces the family to
  be empty, which is correct).
-/

section rooted
variable {α : Type*} [DecidableEq α] [Fintype α]

/-- Rooted families. -/
def Rooted (G : Finset (Finset α)) : Prop :=
  ∀ C ∈ G, ∃ x ∈ C, ∀ D : Finset α, x ∈ D → D ⊆ C → D ∈ G

/-- Complements of the sets missing from `F`. -/
def missingCompl (F : Finset (Finset α)) : Finset (Finset α) := univ.filter (fun C => Cᶜ ∉ F)

omit [DecidableEq α] in
lemma card_compl_le_one {C : Finset α} [DecidableEq α] (h : Fintype.card α - 1 ≤ C.card) :
    Cᶜ = ∅ ∨ ∃ i, Cᶜ = {i} := by
  have hc : Cᶜ.card ≤ 1 := by rw [card_compl]; omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hc with h0 | h1
  · left; exact card_eq_zero.1 h0
  · right; exact card_eq_one.1 h1

/-- **Theorem D1.** -/
theorem isT1_iff_rooted (F : Finset (Finset α)) :
    IsT1 F ↔ Rooted (missingCompl F) ∧
      ∀ C ∈ missingCompl F, 1 ≤ C.card ∧ C.card ≤ Fintype.card α - 2 := by
  constructor
  · rintro ⟨hi, hu, he, hs⟩
    refine ⟨?_, ?_⟩
    · intro C hC
      have hCF : Cᶜ ∉ F := (mem_filter.1 hC).2
      set V := (F.filter (fun X => Cᶜ ⊆ X)).inf id with hV
      have hVF : V ∈ F := inf_mem_of_interClosed hi hu _ (filter_subset _ _)
      have hCV : Cᶜ ⊆ V := by
        refine Finset.inf_induction (p := (Cᶜ ⊆ ·)) (subset_univ _) ?_ ?_
        · intro X hX Y hY; exact subset_inter hX hY
        · intro X hX; exact (mem_filter.1 hX).2
      have hne : V ≠ Cᶜ := fun h => hCF (h ▸ hVF)
      obtain ⟨x, hxV, hxC⟩ : ∃ x ∈ V, x ∉ Cᶜ := by
        by_contra hall
        push Not at hall
        exact hne (Subset.antisymm hall hCV)
      refine ⟨x, by simpa using hxC, fun D hxD hDC => ?_⟩
      rw [missingCompl, mem_filter]
      refine ⟨mem_univ _, fun hDF => ?_⟩
      have hle : V ⊆ Dᶜ := Finset.inf_le (f := id) (mem_filter.2 ⟨hDF, compl_subset_compl.2 hDC⟩)
      exact (mem_compl.1 (hle hxV)) hxD
    · intro C hC
      have hCF : Cᶜ ∉ F := (mem_filter.1 hC).2
      constructor
      · by_contra h0
        push Not at h0
        have : C = ∅ := card_eq_zero.1 (by omega)
        subst this
        exact hCF (by simpa using hu)
      · by_contra hbig
        push Not at hbig
        rcases card_compl_le_one (C := C) (by omega) with h | ⟨i, h⟩
        · exact hCF (h ▸ he)
        · exact hCF (h ▸ hs i)
  · rintro ⟨hr, hsz⟩
    have mem_of : ∀ X : Finset α, (X ∉ F → Xᶜ ∈ missingCompl F) := by
      intro X hX; rw [missingCompl, mem_filter, compl_compl]; exact ⟨mem_univ _, hX⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro X hX Y hY
      by_contra hXY
      have hC := mem_of _ hXY
      obtain ⟨x, hxC, hroot⟩ := hr _ hC
      rw [compl_inter] at hxC hroot
      rcases mem_union.1 hxC with hx | hx
      · have := hroot Xᶜ hx subset_union_left
        rw [missingCompl, mem_filter, compl_compl] at this
        exact this.2 hX
      · have := hroot Yᶜ hx subset_union_right
        rw [missingCompl, mem_filter, compl_compl] at this
        exact this.2 hY
    · by_contra hu
      have := (hsz _ (mem_of _ hu)).1
      simp at this
    · by_contra he
      have h := hsz _ (mem_of _ he)
      rw [compl_empty, card_univ] at h
      omega
    · intro i
      by_contra hi
      have h := hsz _ (mem_of _ hi)
      rw [card_compl, card_singleton] at h
      have : 0 < Fintype.card α := Fintype.card_pos_iff.2 ⟨i⟩
      omega

/-- **Lemma D2.** A member `C` of a rooted family contains at least `2 ^ (|C| - 1)` members. -/
theorem two_pow_le_of_rooted {G : Finset (Finset α)} (hG : Rooted G) {C : Finset α} (hC : C ∈ G) :
    2 ^ (C.card - 1) ≤ (G.filter (· ⊆ C)).card := by
  obtain ⟨x, hxC, hroot⟩ := hG C hC
  have hcard : ((C.erase x).powerset.image (insert x)).card = 2 ^ (C.card - 1) := by
    rw [card_image_of_injOn, card_powerset, card_erase_of_mem hxC]
    intro A hA B hB hAB
    have hA' : x ∉ A := fun h => by
      have := mem_powerset.1 (mem_coe.1 hA) h; simp at this
    have hB' : x ∉ B := fun h => by
      have := mem_powerset.1 (mem_coe.1 hB) h; simp at this
    rw [← erase_insert hA', ← erase_insert hB']
    exact congrArg (fun S => S.erase x) hAB
  rw [← hcard]
  apply card_le_card
  intro D hD
  obtain ⟨A, hA, rfl⟩ := mem_image.1 hD
  have hAC : A ⊆ C := (mem_powerset.1 hA).trans (erase_subset _ _)
  have hsub : insert x A ⊆ C := insert_subset hxC hAC
  exact mem_filter.2 ⟨hroot _ (mem_insert_self _ _) hsub, hsub⟩

/-- **Lemma D3.** The support of a rooted family has at most as many points as the family has members. -/
theorem card_support_le_of_rooted {G : Finset (Finset α)} (hG : Rooted G) :
    (G.biUnion id).card ≤ G.card := by
  classical
  -- every point `p` of the support with `{p} ∉ G` has `x ≠ p` with `{x, p} ∈ G` and `{x} ∈ G`
  have key : ∀ p ∈ G.biUnion id, ({p} : Finset α) ∉ G →
      ∃ x, x ≠ p ∧ ({x, p} : Finset α) ∈ G ∧ ({x} : Finset α) ∈ G := by
    intro p hp hps
    obtain ⟨C, hCG, hpC⟩ := mem_biUnion.1 hp
    obtain ⟨x, hxC, hroot⟩ := hG C hCG
    have hxp : x ≠ p := by
      rintro rfl
      exact hps (hroot {x} (mem_singleton_self _) (singleton_subset_iff.2 hxC))
    refine ⟨x, hxp, ?_, hroot {x} (mem_singleton_self _) (singleton_subset_iff.2 hxC)⟩
    exact hroot {x, p} (mem_insert_self _ _) (insert_subset hxC (singleton_subset_iff.2 hpC))
  let f : α → α := fun p =>
    if h : ∃ x, x ≠ p ∧ ({x, p} : Finset α) ∈ G ∧ ({x} : Finset α) ∈ G then Classical.choose h else p
  have hf : ∀ p ∈ G.biUnion id, ({p} : Finset α) ∉ G →
      f p ≠ p ∧ ({f p, p} : Finset α) ∈ G ∧ ({f p} : Finset α) ∈ G := by
    intro p hp hps
    have h := key p hp hps
    simp only [f, dif_pos h]
    exact Classical.choose_spec h
  let φ : α → Finset α := fun p => if ({p} : Finset α) ∈ G then {p} else {f p, p}
  refine card_le_card_of_injOn φ ?_ ?_
  · intro p hp
    rw [mem_coe] at hp ⊢
    by_cases hps : ({p} : Finset α) ∈ G
    · simp only [φ, if_pos hps]; exact hps
    · simp only [φ, if_neg hps]; exact (hf p hp hps).2.1
  · intro p hp q hq hpq
    rw [mem_coe] at hp hq
    simp only [φ] at hpq
    by_cases hps : ({p} : Finset α) ∈ G <;> by_cases hqs : ({q} : Finset α) ∈ G
    · rw [if_pos hps, if_pos hqs] at hpq; exact singleton_injective hpq
    · rw [if_pos hps, if_neg hqs] at hpq
      have := congrArg Finset.card hpq
      rw [card_singleton, card_pair (hf q hq hqs).1] at this
      omega
    · rw [if_neg hps, if_pos hqs] at hpq
      have := congrArg Finset.card hpq
      rw [card_singleton, card_pair (hf p hp hps).1] at this
      omega
    · rw [if_neg hps, if_neg hqs] at hpq
      by_contra hne
      have hp' : p ∈ ({f q, q} : Finset α) := hpq ▸ mem_insert_of_mem (mem_singleton_self p)
      rcases mem_insert.1 hp' with h | h
      · exact hps (h ▸ (hf q hq hqs).2.2)
      · exact hne (mem_singleton.1 h)

end rooted


/-! ## Meet-irreducibles and the slicing bound (core of Theorem H)

Plain-language reading:
* `IsMeetIrr F Y` : `Y ∈ F`, `Y ≠ univ`, and `Y` is not the intersection of the members of `F` strictly
  containing it.
* `miInf_eq` : every member of a finite family is the intersection of its meet-irreducible members
  containing it (the empty intersection being `univ`).
* `card_meetIrr_meets_pair_le` : for `i ≠ j`, the Moore families all of whose meet-irreducibles meet `{i, j}`
  number at most `N (|α| - 2) ^ 3`.
-/

section meetirr
variable {α : Type*} [DecidableEq α] [Fintype α]

def IsMeetIrr (F : Finset (Finset α)) (Y : Finset α) : Prop :=
  Y ∈ F ∧ Y ≠ univ ∧ (F.filter (fun Z => Y ⊂ Z)).inf id ≠ Y

instance (F : Finset (Finset α)) (Y : Finset α) : Decidable (IsMeetIrr F Y) := by
  unfold IsMeetIrr; infer_instance

/-- The intersection of the meet-irreducible members containing `Y`. -/
def miInf (F : Finset (Finset α)) (Y : Finset α) : Finset α :=
  (F.filter (fun M => IsMeetIrr F M ∧ Y ⊆ M)).inf id

lemma subset_miInf (F : Finset (Finset α)) (Y : Finset α) : Y ⊆ miInf F Y := by
  unfold miInf
  exact Finset.le_inf (fun M hM => (mem_filter.1 hM).2.2)

/-- Every member is the intersection of the meet-irreducible members containing it (this holds for any
finite family, by downward induction on size). -/
theorem miInf_eq {F : Finset (Finset α)} : ∀ Y ∈ F, miInf F Y = Y := by
  suffices h : ∀ k : ℕ, ∀ Y ∈ F, Fintype.card α - Y.card = k → miInf F Y = Y from
    fun Y hY => h _ Y hY rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro Y hY hk
    refine Subset.antisymm ?_ (subset_miInf F Y)
    by_cases hYu : Y = univ
    · subst hYu; exact subset_univ _
    by_cases hmi : IsMeetIrr F Y
    · exact Finset.inf_le (f := id) (mem_filter.2 ⟨hY, hmi, Subset.refl _⟩)
    · have hinf : (F.filter (fun Z => Y ⊂ Z)).inf id = Y := by
        by_contra h; exact hmi ⟨hY, hYu, h⟩
      suffices hs : miInf F Y ⊆ (F.filter (fun Z => Y ⊂ Z)).inf id by rwa [hinf] at hs
      refine Finset.le_inf (fun Z hZ => ?_)
      obtain ⟨hZF, hYZ⟩ := mem_filter.1 hZ
      have hlt : Fintype.card α - Z.card < k := by
        have h1 : Y.card < Z.card := card_lt_card hYZ
        have h2 : Z.card ≤ Fintype.card α := card_le_univ Z
        omega
      have hZeq := ih _ hlt Z hZF rfl
      calc miInf F Y ≤ miInf F Z := by
            unfold miInf
            apply Finset.inf_mono
            intro M hM
            obtain ⟨hMF, hMmi, hZM⟩ := mem_filter.1 hM
            exact mem_filter.2 ⟨hMF, hMmi, hYZ.subset.trans hZM⟩
        _ = Z := hZeq

/-- Two Moore families whose meet-irreducibles all satisfy `P` and which agree on `P`-sets coincide. -/
lemma eq_of_meetIrr_sub {F G : Finset (Finset α)} (P : Finset α → Prop) [DecidablePred P]
    (hF : InterClosed F) (hFu : (univ : Finset α) ∈ F) (hG : InterClosed G) (hGu : (univ : Finset α) ∈ G)
    (hFP : ∀ M, IsMeetIrr F M → P M) (hGP : ∀ M, IsMeetIrr G M → P M)
    (hagree : F.filter P = G.filter P) : F = G := by
  have key : ∀ (A B : Finset (Finset α)), InterClosed A → (univ : Finset α) ∈ A →
      InterClosed B → (univ : Finset α) ∈ B → (∀ M, IsMeetIrr A M → P M) →
      A.filter P = B.filter P → A ⊆ B := by
    intro A B hA hAu hB hBu hAP hAB Y hY
    rw [← miInf_eq Y hY]
    apply inf_mem_of_interClosed hB hBu
    intro M hM
    obtain ⟨hMA, hMmi, _⟩ := mem_filter.1 hM
    have : M ∈ A.filter P := mem_filter.2 ⟨hMA, hAP M hMmi⟩
    rw [hAB] at this
    exact (mem_filter.1 this).1
  exact Subset.antisymm (key F G hF hFu hG hGu hFP hagree)
    (key G F hG hGu hF hFu hGP hagree.symm)

/-- **Core of Theorem H.** -/
theorem card_meetIrr_meets_pair_le (i j : α) (hij : i ≠ j) :
    ((MooreFam α).filter (fun F => ∀ M, IsMeetIrr F M → i ∈ M ∨ j ∈ M)).card ≤
      N (Fintype.card α - 2) ^ 3 := by
  set T : Finset α := {i, j} with hT
  have hTc : T.card = 2 := card_pair hij
  let P : Finset α → Finset (Finset (Finset α)) := fun T₀ =>
    (ICFam α).filter (fun G => ∀ X ∈ G, X ∩ T = T₀)
  have hP : ∀ T₀, (P T₀).card ≤ N (Fintype.card α - 2) := by
    intro T₀; have := card_restrict_le T T₀; rwa [hTc] at this
  let φ : Finset (Finset α) → Finset (Finset α) × Finset (Finset α) × Finset (Finset α) := fun F =>
    (F.filter (fun X => X ∩ T = {i}), F.filter (fun X => X ∩ T = {j}), F.filter (fun X => X ∩ T = T))
  have hslice : ∀ F : Finset (Finset α), InterClosed F → ∀ T₀ : Finset α,
      F.filter (fun X => X ∩ T = T₀) ∈ P T₀ := by
    intro F hF T₀
    refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, interClosed_filter hF _ ?_⟩,
      fun X hX => (mem_filter.1 hX).2⟩
    intro X Y hX hY
    calc X ∩ Y ∩ T = (X ∩ T) ∩ (Y ∩ T) := by
          ext x; simp only [mem_inter]; tauto
      _ = T₀ := by rw [hX, hY, inter_self]
  calc _ ≤ (P {i} ×ˢ P {j} ×ˢ P T).card := by
        refine card_le_card_of_injOn φ ?_ ?_
        · intro F hF
          have hF : (InterClosed F ∧ (univ : Finset α) ∈ F) ∧
              ∀ M, IsMeetIrr F M → i ∈ M ∨ j ∈ M := by simpa [MooreFam] using hF
          rw [mem_coe, mem_product, mem_product]
          exact ⟨hslice F hF.1.1 _, hslice F hF.1.1 _, hslice F hF.1.1 _⟩
        · intro F hF G hG h
          have hF : (InterClosed F ∧ (univ : Finset α) ∈ F) ∧
              ∀ M, IsMeetIrr F M → i ∈ M ∨ j ∈ M := by simpa [MooreFam] using hF
          have hG : (InterClosed G ∧ (univ : Finset α) ∈ G) ∧
              ∀ M, IsMeetIrr G M → i ∈ M ∨ j ∈ M := by simpa [MooreFam] using hG
          simp only [φ, Prod.mk.injEq] at h
          obtain ⟨h1, h2, h3⟩ := h
          refine eq_of_meetIrr_sub (fun X => i ∈ X ∨ j ∈ X) hF.1.1 hF.1.2 hG.1.1 hG.1.2
            hF.2 hG.2 ?_
          ext X
          simp only [mem_filter]
          by_cases hi : i ∈ X <;> by_cases hj : j ∈ X
          · have hX : X ∩ T = T := by
              rw [hT]; ext x; simp only [mem_inter, mem_insert, mem_singleton]
              constructor
              · exact fun h => h.2
              · rintro (rfl | rfl) <;> simp_all
            have := congrArg (X ∈ ·) h3; simp only [mem_filter, hX, and_true] at this
            simp only [hi, true_or, and_true]; exact Iff.of_eq this
          · have hX : X ∩ T = {i} := by
              rw [hT]; ext x; simp only [mem_inter, mem_insert, mem_singleton]
              constructor
              · rintro ⟨hx, rfl | rfl⟩
                · rfl
                · exact absurd hx hj
              · rintro rfl; exact ⟨hi, Or.inl rfl⟩
            have := congrArg (X ∈ ·) h1; simp only [mem_filter, hX, and_true] at this
            simp only [hi, true_or, and_true]; exact Iff.of_eq this
          · have hX : X ∩ T = {j} := by
              rw [hT]; ext x; simp only [mem_inter, mem_insert, mem_singleton]
              constructor
              · rintro ⟨hx, rfl | rfl⟩
                · exact absurd hx hi
                · rfl
              · rintro rfl; exact ⟨hj, Or.inr rfl⟩
            have := congrArg (X ∈ ·) h2; simp only [mem_filter, hX, and_true] at this
            simp only [hj, or_true, and_true]; exact Iff.of_eq this
          · simp [hi, hj]
    _ = (P {i}).card * ((P {j}).card * (P T).card) := by rw [card_product, card_product]
    _ ≤ N (Fintype.card α - 2) * (N (Fintype.card α - 2) * N (Fintype.card α - 2)) :=
        Nat.mul_le_mul (hP _) (Nat.mul_le_mul (hP _) (hP _))
    _ = N (Fintype.card α - 2) ^ 3 := by ring

end meetirr


/-! ## Theorem C core: families in which every member containing `X` contains a further point `c`

Plain-language reading of `card_dep_set_le`: for a finite set `X` and a point `c ∉ X`, the number of
∩-closed families on `α` in which every member containing `X` also contains `c` is at most
`N (|α| - (|X| + 1)) ^ (2 ^ (|X| + 1) - 1)`.  (Slicing by the trace on `T = X ∪ {c}`: the trace `X` never
occurs, and each of the other `2^(|X|+1) - 1` slices is an ∩-closed family on the remaining points.)
-/

section slicesC
variable {α : Type*} [DecidableEq α] [Fintype α]

theorem card_dep_set_le (X : Finset α) (c : α) (hc : c ∉ X) :
    ((ICFam α).filter (fun F => ∀ Y ∈ F, X ⊆ Y → c ∈ Y)).card ≤
      N (Fintype.card α - (X.card + 1)) ^ (2 ^ (X.card + 1) - 1) := by
  set T : Finset α := insert c X with hT
  have hTc : T.card = X.card + 1 := card_insert_of_notMem hc
  set Pats : Finset (Finset α) := T.powerset.erase X with hPats
  have hPc : Pats.card = 2 ^ (X.card + 1) - 1 := by
    rw [hPats, card_erase_of_mem (mem_powerset.2 (subset_insert c X)), card_powerset, hTc]
  let S : Pats → Finset (Finset (Finset α)) := fun P =>
    (ICFam α).filter (fun G => ∀ Y ∈ G, Y ∩ T = P.1)
  have hS : ∀ P, (S P).card ≤ N (Fintype.card α - (X.card + 1)) := by
    intro P; have := card_restrict_le T P.1; rwa [hTc] at this
  let φ : Finset (Finset α) → (∀ P : Pats, Finset (Finset α)) :=
    fun F P => F.filter (fun Y => Y ∩ T = P.1)
  calc _ ≤ (Fintype.piFinset S).card := by
        refine card_le_card_of_injOn φ ?_ ?_
        · intro F hF
          have hF : InterClosed F ∧ ∀ Y ∈ F, X ⊆ Y → c ∈ Y := by simpa [ICFam] using hF
          rw [mem_coe, Fintype.mem_piFinset]
          intro P
          refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, interClosed_filter hF.1 _ ?_⟩,
            fun Y hY => (mem_filter.1 hY).2⟩
          intro Y Z hY hZ
          calc Y ∩ Z ∩ T = (Y ∩ T) ∩ (Z ∩ T) := by ext x; simp only [mem_inter]; tauto
            _ = P.1 := by rw [hY, hZ, inter_self]
        · intro F hF G hG h
          have hF : InterClosed F ∧ ∀ Y ∈ F, X ⊆ Y → c ∈ Y := by simpa [ICFam] using hF
          have hG : InterClosed G ∧ ∀ Y ∈ G, X ⊆ Y → c ∈ Y := by simpa [ICFam] using hG
          ext Y
          by_cases hYX : Y ∩ T = X
          · -- such Y lies in neither family
            have hXY : X ⊆ Y := by
              intro x hx
              have : x ∈ Y ∩ T := hYX ▸ hx
              exact (mem_inter.1 this).1
            have hcY : c ∉ Y := by
              intro hcy
              have : c ∈ Y ∩ T := mem_inter.2 ⟨hcy, mem_insert_self c X⟩
              rw [hYX] at this; exact hc this
            constructor
            · intro hYF; exact absurd (hF.2 Y hYF hXY) hcY
            · intro hYG; exact absurd (hG.2 Y hYG hXY) hcY
          · have hP : Y ∩ T ∈ Pats := by
              rw [hPats]; exact mem_erase.2 ⟨hYX, mem_powerset.2 inter_subset_right⟩
            have := congrArg (fun f => Y ∈ f ⟨Y ∩ T, hP⟩) h
            simpa [φ] using this
    _ = ∏ P : Pats, (S P).card := Fintype.card_piFinset S
    _ ≤ ∏ _P : Pats, N (Fintype.card α - (X.card + 1)) :=
        Finset.prod_le_prod' (fun P _ => hS P)
    _ = N (Fintype.card α - (X.card + 1)) ^ (2 ^ (X.card + 1) - 1) := by
        rw [Finset.prod_const, card_univ, Fintype.card_coe, hPc]

end slicesC


/-! ## Theorem F core: slicing a σ-invariant family along the support of σ

Plain-language reading of `card_fixed_le_slices`: let `σ` fix every point outside `T`, and let `Pats` be a family
of sets such that every subset `Q ⊆ T` is of the form `σ^i • P` for some `P ∈ Pats` and `i : ℕ`.  Then the number of
`σ`-invariant ∩-closed families on `α` is at most `N (|α| - |T|) ^ |Pats|`.
(With `Pats` a set of orbit representatives this is the upper bound of Theorem F.)
-/

section sliceF
open Pointwise
variable {α : Type*} [DecidableEq α] [Fintype α]

omit [Fintype α] in
lemma smul_pow_fixed {σ : Equiv.Perm α} {F : Finset (Finset α)} (h : σ • F = F) (i : ℕ) :
    (σ ^ i) • F = F := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ, mul_smul, h, ih]

lemma smul_T_eq {σ : Equiv.Perm α} {T : Finset α} (hT : ∀ x, x ∉ T → σ x = x) : σ • T = T := by
  have hsub : σ • T ⊆ T := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_smul_finset.1 hy
    by_contra hy'
    have h1 : σ (σ x) = σ x := hT _ hy'
    have h2 : σ x = x := σ.injective h1
    rw [Equiv.Perm.smul_def, h2] at hy'
    exact hy' hx
  exact eq_of_subset_of_card_le hsub (by rw [card_smul_finset])

theorem card_fixed_le_slices (σ : Equiv.Perm α) (T : Finset α) (hT : ∀ x, x ∉ T → σ x = x)
    (Pats : Finset (Finset α)) (hP : ∀ Q ⊆ T, ∃ P ∈ Pats, ∃ i : ℕ, (σ ^ i) • P = Q) :
    ((ICFam α).filter (fun F => σ • F = F)).card ≤ N (Fintype.card α - T.card) ^ Pats.card := by
  have hTs : σ • T = T := smul_T_eq hT
  have hTpow : ∀ i : ℕ, (σ ^ i) • T = T := fun i => by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, mul_smul, hTs, ih]
  let S : Pats → Finset (Finset (Finset α)) := fun P =>
    (ICFam α).filter (fun G => ∀ Y ∈ G, Y ∩ T = P.1)
  have hS : ∀ P, (S P).card ≤ N (Fintype.card α - T.card) := fun P => card_restrict_le T P.1
  let φ : Finset (Finset α) → (∀ P : Pats, Finset (Finset α)) :=
    fun F P => F.filter (fun Y => Y ∩ T = P.1)
  calc _ ≤ (Fintype.piFinset S).card := by
        refine card_le_card_of_injOn φ ?_ ?_
        · intro F hF
          have hF : InterClosed F ∧ σ • F = F := by simpa [ICFam] using hF
          rw [mem_coe, Fintype.mem_piFinset]
          intro P
          refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, interClosed_filter hF.1 _ ?_⟩,
            fun Y hY => (mem_filter.1 hY).2⟩
          intro Y Z hY hZ
          calc Y ∩ Z ∩ T = (Y ∩ T) ∩ (Z ∩ T) := by ext x; simp only [mem_inter]; tauto
            _ = P.1 := by rw [hY, hZ, inter_self]
        · intro F hF G hG h
          have hF : InterClosed F ∧ σ • F = F := by simpa [ICFam] using hF
          have hG : InterClosed G ∧ σ • G = G := by simpa [ICFam] using hG
          ext X
          obtain ⟨P, hPm, i, hi⟩ := hP (X ∩ T) inter_subset_right
          set g := σ ^ i with hg
          have hY : g⁻¹ • X ∩ T = P := by
            have : g⁻¹ • T = T := by
              conv_lhs => rw [← hTpow i]
              rw [← hg, inv_smul_smul]
            rw [← this, ← smul_finset_inter, ← hi, inv_smul_smul]
          rw [mem_iff_inv_smul_mem (smul_pow_fixed hF.2 i) X,
            mem_iff_inv_smul_mem (smul_pow_fixed hG.2 i) X]
          have := congrArg (fun f => g⁻¹ • X ∈ f ⟨P, hPm⟩) h
          simpa [φ, hY] using this
    _ = ∏ P : Pats, (S P).card := Fintype.card_piFinset S
    _ ≤ ∏ _P : Pats, N (Fintype.card α - T.card) := Finset.prod_le_prod' (fun P _ => hS P)
    _ = N (Fintype.card α - T.card) ^ Pats.card := by
        rw [Finset.prod_const, card_univ, Fintype.card_coe]

end sliceF


/-! ## Theorem B″ case (i): a permutation with a cycle of length ≥ 3

Plain-language reading of `card_fixed_le_of_three_cycle`: if `σ a = b`, `σ b = c` with `a, b, c` pairwise distinct,
then the number of `σ`-invariant ∩-closed families on `α` is at most `N (|α| - 1) * N (|α| - 3)`.
-/

section threecycle
open Pointwise
variable {α : Type*} [DecidableEq α] [Fintype α]

theorem card_fixed_le_of_three_cycle (σ : Equiv.Perm α) (a b c : α) (hb : σ a = b) (hc : σ b = c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ((ICFam α).filter (fun F => σ • F = F)).card ≤
      N (Fintype.card α - 1) * N (Fintype.card α - 3) := by
  let P1 := (ICFam α).filter (fun G => ∀ X ∈ G, X ∩ {a} = ∅)
  let T3 : Finset α := {a, b, c}
  have hT3 : T3.card = 3 := by
    simp only [T3]
    rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]
  let P2 := (ICFam α).filter (fun G => ∀ X ∈ G, X ∩ T3 = T3)
  have hP1 : P1.card ≤ N (Fintype.card α - 1) := by
    simpa using card_restrict_le ({a} : Finset α) ∅
  have hP2 : P2.card ≤ N (Fintype.card α - 3) := by
    have := card_restrict_le T3 T3; rwa [hT3] at this
  have hsq : (σ ^ 2) • a = c := by
    rw [pow_two, mul_smul, Equiv.Perm.smul_def, Equiv.Perm.smul_def, hb, hc]
  calc _ ≤ (P1 ×ˢ P2).card := by
        refine card_le_card_of_injOn
          (fun F => (F.filter (fun X => a ∉ X), F.filter (fun X => a ∈ X ∧ b ∈ X ∧ c ∈ X))) ?_ ?_
        · intro F hF
          have hF : InterClosed F ∧ σ • F = F := by simpa [ICFam] using hF
          rw [mem_coe, mem_product]
          constructor
          · simp only [P1, ICFam, mem_filter, mem_univ, true_and]
            refine ⟨interClosed_filter hF.1 _ ?_, ?_⟩
            · intro X Y hX _ h; exact hX (mem_inter.1 h).1
            · intro X hX
              try rw [mem_filter] at hX
              ext x; simp only [mem_inter, mem_singleton, notMem_empty, iff_false, not_and]
              rintro hx rfl; exact hX.2 hx
          · simp only [P2, ICFam, mem_filter, mem_univ, true_and]
            refine ⟨interClosed_filter hF.1 _ ?_, ?_⟩
            · intro X Y hX hY
              exact ⟨mem_inter.2 ⟨hX.1, hY.1⟩, mem_inter.2 ⟨hX.2.1, hY.2.1⟩,
                mem_inter.2 ⟨hX.2.2, hY.2.2⟩⟩
            · intro X hX
              try rw [mem_filter] at hX
              refine inter_eq_right.2 ?_
              intro x hx
              simp only [T3, mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl | rfl
              · exact hX.2.1
              · exact hX.2.2.1
              · exact hX.2.2.2
        · intro F hF G hG h
          have hF : InterClosed F ∧ σ • F = F := by simpa [ICFam] using hF
          have hG : InterClosed G ∧ σ • G = G := by simpa [ICFam] using hG
          simp only [Prod.mk.injEq] at h
          obtain ⟨h1, h2⟩ := h
          -- membership of sets avoiding `a` agrees
          have avoid : ∀ Y : Finset α, a ∉ Y → (Y ∈ F ↔ Y ∈ G) := by
            intro Y hY
            have := congrArg (Y ∈ ·) h1
            simpa [hY] using this
          ext X
          by_cases haX : a ∈ X
          · by_cases hbX : b ∈ X
            · by_cases hcX : c ∈ X
              · have := congrArg (X ∈ ·) h2
                simpa [haX, hbX, hcX] using this
              · -- use σ²: a ∉ (σ²)⁻¹ • X since σ² a = c ∉ X
                rw [mem_iff_inv_smul_mem (smul_pow_fixed hF.2 2) X,
                  mem_iff_inv_smul_mem (smul_pow_fixed hG.2 2) X]
                apply avoid
                rw [mem_inv_smul_finset_iff, hsq]; exact hcX
            · rw [mem_iff_inv_smul_mem hF.2 X, mem_iff_inv_smul_mem hG.2 X]
              apply avoid
              rw [mem_inv_smul_finset_iff, Equiv.Perm.smul_def, hb]; exact hbX
          · exact avoid X haX
    _ = P1.card * P2.card := card_product _ _
    _ ≤ _ := Nat.mul_le_mul hP1 hP2

end threecycle


/-! ## D7 core: the Moore-family version of D1

Plain-language reading of `isMoore_iff_rooted`: `F` is a Moore family (∩-closed and containing `univ`) iff the
complements of the sets missing from `F` form a rooted family of nonempty sets.
-/

section mooreRooted
variable {α : Type*} [DecidableEq α] [Fintype α]

theorem isMoore_iff_rooted (F : Finset (Finset α)) :
    (InterClosed F ∧ (univ : Finset α) ∈ F) ↔
      Rooted (missingCompl F) ∧ ∀ C ∈ missingCompl F, 1 ≤ C.card := by
  constructor
  · rintro ⟨hi, hu⟩
    refine ⟨?_, ?_⟩
    · intro C hC
      have hCF : Cᶜ ∉ F := (mem_filter.1 hC).2
      set V := (F.filter (fun X => Cᶜ ⊆ X)).inf id with hV
      have hVF : V ∈ F := inf_mem_of_interClosed hi hu _ (filter_subset _ _)
      have hCV : Cᶜ ⊆ V := by
        refine Finset.inf_induction (p := (Cᶜ ⊆ ·)) (subset_univ _) ?_ ?_
        · intro X hX Y hY; exact subset_inter hX hY
        · intro X hX; exact (mem_filter.1 hX).2
      have hne : V ≠ Cᶜ := fun h => hCF (h ▸ hVF)
      obtain ⟨x, hxV, hxC⟩ : ∃ x ∈ V, x ∉ Cᶜ := by
        by_contra hall
        push Not at hall
        exact hne (Subset.antisymm hall hCV)
      refine ⟨x, by simpa using hxC, fun D hxD hDC => ?_⟩
      rw [missingCompl, mem_filter]
      refine ⟨mem_univ _, fun hDF => ?_⟩
      have hle : V ⊆ Dᶜ := Finset.inf_le (f := id) (mem_filter.2 ⟨hDF, compl_subset_compl.2 hDC⟩)
      exact (mem_compl.1 (hle hxV)) hxD
    · intro C hC
      have hCF : Cᶜ ∉ F := (mem_filter.1 hC).2
      by_contra h0
      push Not at h0
      have : C = ∅ := card_eq_zero.1 (by omega)
      subst this
      exact hCF (by simpa using hu)
  · rintro ⟨hr, hsz⟩
    have mem_of : ∀ X : Finset α, (X ∉ F → Xᶜ ∈ missingCompl F) := by
      intro X hX; rw [missingCompl, mem_filter, compl_compl]; exact ⟨mem_univ _, hX⟩
    refine ⟨?_, ?_⟩
    · intro X hX Y hY
      by_contra hXY
      have hC := mem_of _ hXY
      obtain ⟨x, hxC, hroot⟩ := hr _ hC
      rw [compl_inter] at hxC hroot
      rcases mem_union.1 hxC with hx | hx
      · have := hroot Xᶜ hx subset_union_left
        rw [missingCompl, mem_filter, compl_compl] at this
        exact this.2 hX
      · have := hroot Yᶜ hx subset_union_right
        rw [missingCompl, mem_filter, compl_compl] at this
        exact this.2 hY
    · by_contra hu
      have := hsz _ (mem_of _ hu)
      simp at this

end mooreRooted


/-! ## Theorem I: transposition-fixed T1 systems inject into single implications

`EFam a b` = Moore families whose point order is exactly `b < a` (contain `∅`, every singleton but `{a}`,
and `{a, b}`; not `{a}`). `card_fixed_swap_le`: #(T1 systems fixed by `(a b)`) ≤ |EFam a b| + |EFam b a|.
`sum_fixed_swap_le`: summing over ordered pairs, using that the `EFam`'s are pairwise disjoint and consist of
non-T1 Moore families containing `∅`: Σ_(a≠b) Fix(a b) ≤ 2·#NonT1E, i.e. C(n,2)·Fix_n(τ) ≤ A102894(n) − L(n).
-/

section implications
open Pointwise
variable {α : Type*} [DecidableEq α]

lemma interClosed_insert {H : Finset (Finset α)} {S : Finset α} (hH : InterClosed H)
    (hS : ∀ X ∈ H, S ∩ X ∈ insert S H) : InterClosed (insert S H) := by
  intro X hX Y hY
  rcases mem_insert.1 hX with h1 | h1 <;> rcases mem_insert.1 hY with h2 | h2
  · rw [h1, h2, inter_self]; exact mem_insert_self _ _
  · rw [h1]; exact hS Y h2
  · rw [h2, inter_comm]; exact hS X h1
  · exact mem_insert_of_mem (hH X h1 Y h2)

variable [Fintype α]

/-- `EFam a b`: Moore families containing `∅` and every singleton except `{a}`, not containing `{a}`,
and containing `{a, b}` — the Moore families whose point order is exactly `b < a`. -/
def EFam (a b : α) : Finset (Finset (Finset α)) :=
  univ.filter (fun F => InterClosed F ∧ (univ : Finset α) ∈ F ∧ (∅ : Finset α) ∈ F ∧
    (∀ z, z ≠ a → ({z} : Finset α) ∈ F) ∧ ({a} : Finset α) ∉ F ∧ ({a, b} : Finset α) ∈ F)

/-- **Theorem I.** The T1 closure systems fixed by the transposition `(a b)` number at most
`|E a b| + |E b a|`. -/
theorem card_fixed_swap_le (a b : α) (hab : a ≠ b) :
    ((T1Fam α).filter (fun F => Equiv.swap a b • F = F)).card ≤
      (EFam a b).card + (EFam b a).card := by
  set τ := Equiv.swap a b with hτ
  have key_a : ∀ X : Finset α, a ∈ τ⁻¹ • X ↔ b ∈ X := by
    intro X; rw [mem_inv_smul_finset_iff, Equiv.Perm.smul_def, hτ, Equiv.swap_apply_left]
  have key_b : ∀ X : Finset α, b ∈ τ⁻¹ • X ↔ a ∈ X := by
    intro X; rw [mem_inv_smul_finset_iff, Equiv.Perm.smul_def, hτ, Equiv.swap_apply_right]
  rw [← card_filter_add_card_filter_not (fun F => ({a, b} : Finset α) ∈ F)]
  apply add_le_add
  · -- case `{a, b} ∈ F`: keep the members `X` with `a ∈ X → b ∈ X`
    refine card_le_card_of_injOn (fun F => F.filter (fun X => a ∈ X → b ∈ X)) ?_ ?_
    · intro F hF
      simp only [coe_filter, Set.mem_ofPred_eq, T1Fam, mem_filter, mem_univ, true_and] at hF
      obtain ⟨⟨⟨hi, hu, he, hs⟩, -⟩, hpair⟩ := hF
      simp only [mem_coe, EFam, mem_filter, mem_univ, true_and]
      refine ⟨?_, ⟨hu, by simp⟩, ⟨he, by simp⟩, ?_, ?_, ⟨hpair, by simp⟩⟩
      · exact interClosed_filter hi _ (fun X Y hX hY h =>
          mem_inter.2 ⟨hX (mem_inter.1 h).1, hY (mem_inter.1 h).2⟩)
      · intro z hz
        refine ⟨hs z, fun h => absurd (mem_singleton.1 h) (Ne.symm hz)⟩
      · rintro ⟨-, h⟩
        exact hab (mem_singleton.1 (h (mem_singleton_self a))).symm
    · intro F hF F' hF' h
      simp only [coe_filter, Set.mem_ofPred_eq, T1Fam, mem_filter, mem_univ, true_and] at hF hF'
      have hinv := hF.1.2
      have hinv' := hF'.1.2
      ext X
      by_cases hX : a ∈ X → b ∈ X
      · have h2 : (a ∈ X → b ∈ X) → (X ∈ F ↔ X ∈ F') := by simpa using congrArg (X ∈ ·) h
        exact h2 hX
      · have hY : a ∈ τ⁻¹ • X → b ∈ τ⁻¹ • X := by
          intro ha'; exact absurd ((key_a X).1 ha') (fun hb => hX (fun _ => hb))
        rw [mem_iff_inv_smul_mem hinv X, mem_iff_inv_smul_mem hinv' X]
        have h2 : (a ∈ τ⁻¹ • X → b ∈ τ⁻¹ • X) → (τ⁻¹ • X ∈ F ↔ τ⁻¹ • X ∈ F') := by
          simpa using congrArg ((τ⁻¹ • X) ∈ ·) h
        exact h2 hY
  · -- case `{a, b} ∉ F`: keep the members `X` with `b ∈ X → a ∈ X`, then add `{a, b}`
    refine card_le_card_of_injOn
      (fun F => insert ({a, b} : Finset α) (F.filter (fun X => b ∈ X → a ∈ X))) ?_ ?_
    · intro F hF
      simp only [coe_filter, Set.mem_ofPred_eq, T1Fam, mem_filter, mem_univ, true_and] at hF
      obtain ⟨⟨⟨hi, hu, he, hs⟩, -⟩, -⟩ := hF
      simp only [mem_coe, EFam, mem_filter, mem_univ, true_and]
      have hbne : ({b} : Finset α) ≠ {a, b} := by
        intro h
        have : a ∈ ({b} : Finset α) := h ▸ mem_insert_self a {b}
        exact hab (mem_singleton.1 this)
      refine ⟨?_, mem_insert_of_mem (mem_filter.2 ⟨hu, fun _ => mem_univ a⟩),
        mem_insert_of_mem (mem_filter.2 ⟨he, fun h => absurd h (notMem_empty b)⟩), ?_, ?_, ?_⟩
      · refine interClosed_insert (interClosed_filter hi _ (fun X Y hX hY h =>
          mem_inter.2 ⟨hX (mem_inter.1 h).1, hY (mem_inter.1 h).2⟩)) ?_
        intro X hX
        rw [mem_filter] at hX
        by_cases hbX : b ∈ X
        · have haX := hX.2 hbX
          have : ({a, b} : Finset α) ∩ X = {a, b} :=
            inter_eq_left.2 (insert_subset haX (singleton_subset_iff.2 hbX))
          rw [this]; exact mem_insert_self _ _
        · by_cases haX : a ∈ X
          · have : ({a, b} : Finset α) ∩ X = {a} := by
              ext x; simp only [mem_inter, mem_insert, mem_singleton]
              constructor
              · rintro ⟨rfl | rfl, hx⟩
                · rfl
                · exact absurd hx hbX
              · rintro rfl; exact ⟨Or.inl rfl, haX⟩
            rw [this]
            exact mem_insert_of_mem (mem_filter.2 ⟨hs a, fun h => absurd (mem_singleton.1 h) hab.symm⟩)
          · have : ({a, b} : Finset α) ∩ X = ∅ := by
              ext x; simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false,
                not_and]
              rintro (rfl | rfl)
              · exact haX
              · exact hbX
            rw [this]
            exact mem_insert_of_mem (mem_filter.2 ⟨he, fun h => absurd h (notMem_empty b)⟩)
      · intro z hz
        exact mem_insert_of_mem (mem_filter.2 ⟨hs z, fun h => absurd (mem_singleton.1 h) (Ne.symm hz)⟩)
      · intro h
        rcases mem_insert.1 h with h | h
        · exact hbne h
        · exact hab (mem_singleton.1 ((mem_filter.1 h).2 (mem_singleton_self b)))
      · rw [pair_comm]; exact mem_insert_self _ _
    · intro F hF F' hF' h
      simp only [coe_filter, Set.mem_ofPred_eq, T1Fam, mem_filter, mem_univ, true_and] at hF hF'
      have hinv := hF.1.2
      have hinv' := hF'.1.2
      have hnp := hF.2
      have hnp' := hF'.2
      -- membership away from `{a, b}` is read off the image
      have read : ∀ Y : Finset α, Y ≠ {a, b} → (b ∈ Y → a ∈ Y) → (Y ∈ F ↔ Y ∈ F') := by
        intro Y hY hr
        have h2 : (b ∈ Y → a ∈ Y) → (Y ∈ F ↔ Y ∈ F') := by simpa [hY] using congrArg (Y ∈ ·) h
        exact h2 hr
      ext X
      by_cases hXp : X = {a, b}
      · subst hXp; exact ⟨fun h => absurd h hnp, fun h => absurd h hnp'⟩
      by_cases hX : b ∈ X → a ∈ X
      · exact read X hXp hX
      · have hbX : b ∈ X := by by_contra h'; exact hX (fun h => absurd h h')
        have haX : a ∉ X := fun h => hX (fun _ => h)
        have hY1 : b ∈ τ⁻¹ • X → a ∈ τ⁻¹ • X := by
          intro h'; exact absurd ((key_b X).1 h') haX
        have hY2 : τ⁻¹ • X ≠ {a, b} := by
          intro h'
          have : b ∈ τ⁻¹ • X := by rw [h']; exact mem_insert_of_mem (mem_singleton_self b)
          exact haX ((key_b X).1 this)
        rw [mem_iff_inv_smul_mem hinv X, mem_iff_inv_smul_mem hinv' X]
        exact read _ hY2 hY1


variable (α) in
/-- Moore families containing `∅` that are not T1 (counted by `A102894(n) - L(n)`). -/
def NonT1E : Finset (Finset (Finset α)) :=
  univ.filter (fun F => InterClosed F ∧ (univ : Finset α) ∈ F ∧ (∅ : Finset α) ∈ F ∧ ¬ IsT1 F)

lemma EFam_subset (a b : α) : EFam a b ⊆ NonT1E α := by
  intro F hF
  simp only [EFam, NonT1E, mem_filter, mem_univ, true_and] at hF ⊢
  exact ⟨hF.1, hF.2.1, hF.2.2.1, fun h => hF.2.2.2.2.1 (h.2.2.2 a)⟩

lemma EFam_disjoint {p q : α × α} (h : p ≠ q) : Disjoint (EFam p.1 p.2) (EFam q.1 q.2) := by
  rw [disjoint_left]
  intro F h1 h2
  simp only [EFam, mem_filter, mem_univ, true_and] at h1 h2
  by_cases hac : p.1 = q.1
  · have hbd : p.2 ≠ q.2 := fun hbd => h (Prod.ext hac hbd)
    have hba : p.2 ≠ p.1 := by
      intro e; apply h1.2.2.2.2.1; have := h1.2.2.2.2.2; rwa [e, pair_eq_singleton] at this
    have hmem := h1.1 _ h1.2.2.2.2.2 _ (hac ▸ h2.2.2.2.2.2)
    have e : ({p.1, p.2} : Finset α) ∩ {p.1, q.2} = {p.1} := by
      ext x; simp only [mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨h | h, h' | h'⟩
        · exact h
        · exact h
        · exact h'
        · exact absurd (h ▸ h') hbd
      · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩
    exact h1.2.2.2.2.1 (e ▸ hmem)
  · exact h2.2.2.2.2.1 (h1.2.2.2.1 q.1 (Ne.symm hac))

/-- **Theorem I, summed.** Over ordered pairs `a ≠ b`, the T1 systems fixed by `(a b)` number at most
twice the non-T1 Moore families containing `∅`; i.e. `C(n,2) · Fix(τ) ≤ A102894(n) - L(n)`. -/
theorem sum_fixed_swap_le :
    ∑ p ∈ (univ : Finset α).offDiag, ((T1Fam α).filter (fun F => Equiv.swap p.1 p.2 • F = F)).card
      ≤ 2 * (NonT1E α).card := by
  have hsw : ∑ p ∈ (univ : Finset α).offDiag, (EFam p.2 p.1).card
      = ∑ p ∈ (univ : Finset α).offDiag, (EFam p.1 p.2).card := by
    refine Finset.sum_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_ ?_
    · intro p hp; simp only [mem_offDiag, mem_univ, true_and] at hp ⊢; exact Ne.symm hp
    · intro p hp; simp only [mem_offDiag, mem_univ, true_and] at hp ⊢; exact Ne.symm hp
    · intro p _; rfl
    · intro p _; rfl
    · intro p _; rfl
  calc _ ≤ ∑ p ∈ (univ : Finset α).offDiag, ((EFam p.1 p.2).card + (EFam p.2 p.1).card) :=
        sum_le_sum fun p hp => card_fixed_swap_le p.1 p.2 (mem_offDiag.1 hp).2.2
    _ = 2 * ∑ p ∈ (univ : Finset α).offDiag, (EFam p.1 p.2).card := by
        rw [sum_add_distrib, hsw, two_mul]
    _ = 2 * ((univ : Finset α).offDiag.biUnion (fun p => EFam p.1 p.2)).card := by
        rw [card_biUnion]
        intro p _ q _ hpq
        exact EFam_disjoint hpq
    _ ≤ 2 * (NonT1E α).card :=
        Nat.mul_le_mul_left _ (card_le_card (biUnion_subset.2 fun p _ => EFam_subset p.1 p.2))


end implications


/-! ## Theorem I″: Fix(a b) ≤ |EFam a b| + (|α| - 2) · N(|α| - 3)^5

Plain-language reading. `card_fixed_le_slices_bad`: as `card_fixed_le_slices`, but traces satisfying `Bad` need not be
reached by `Pats`, for families none of whose members has a `Bad` trace. `card_fixed_swap_dep_le`: for distinct
`a, b, c`, the `(a b)`-invariant ∩-closed families in which every member containing `a` and `b` contains `c` number at
most `N(|α| - 3)^5`. `card_fixed_swap_le_I2`: the T1 systems fixed by `(a b)` number at most
`|EFam a b| + (|α| - 2) · N(|α| - 3)^5` (those containing `{a, b}` inject into `EFam a b`; for the others some `c`
lies in every member containing `a` and `b`).
-/

section caseTwo
open Pointwise
variable {α : Type*} [DecidableEq α] [Fintype α]

theorem card_fixed_le_slices_bad (σ : Equiv.Perm α) (T : Finset α) (hT : ∀ x, x ∉ T → σ x = x)
    (Bad : Finset α → Prop) [DecidablePred Bad]
    (Pats : Finset (Finset α)) (hP : ∀ Q ⊆ T, ¬ Bad Q → ∃ P ∈ Pats, ∃ i : ℕ, (σ ^ i) • P = Q) :
    ((ICFam α).filter (fun F => σ • F = F ∧ ∀ X ∈ F, ¬ Bad (X ∩ T))).card ≤
      N (Fintype.card α - T.card) ^ Pats.card := by
  have hTs : σ • T = T := smul_T_eq hT
  have hTpow : ∀ i : ℕ, (σ ^ i) • T = T := fun i => by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, mul_smul, hTs, ih]
  let S : Pats → Finset (Finset (Finset α)) := fun P =>
    (ICFam α).filter (fun G => ∀ Y ∈ G, Y ∩ T = P.1)
  have hS : ∀ P, (S P).card ≤ N (Fintype.card α - T.card) := fun P => card_restrict_le T P.1
  let φ : Finset (Finset α) → (∀ P : Pats, Finset (Finset α)) :=
    fun F P => F.filter (fun Y => Y ∩ T = P.1)
  calc _ ≤ (Fintype.piFinset S).card := by
        refine card_le_card_of_injOn φ ?_ ?_
        · intro F hF
          have hF : InterClosed F ∧ σ • F = F ∧ ∀ X ∈ F, ¬ Bad (X ∩ T) := by simpa [ICFam] using hF
          rw [mem_coe, Fintype.mem_piFinset]
          intro P
          refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, interClosed_filter hF.1 _ ?_⟩,
            fun Y hY => (mem_filter.1 hY).2⟩
          intro Y Z hY hZ
          calc Y ∩ Z ∩ T = (Y ∩ T) ∩ (Z ∩ T) := by ext x; simp only [mem_inter]; tauto
            _ = P.1 := by rw [hY, hZ, inter_self]
        · intro F hF G hG h
          have hF : InterClosed F ∧ σ • F = F ∧ ∀ X ∈ F, ¬ Bad (X ∩ T) := by simpa [ICFam] using hF
          have hG : InterClosed G ∧ σ • G = G ∧ ∀ X ∈ G, ¬ Bad (X ∩ T) := by simpa [ICFam] using hG
          ext X
          by_cases hB : Bad (X ∩ T)
          · exact ⟨fun hx => absurd hB (hF.2.2 X hx), fun hx => absurd hB (hG.2.2 X hx)⟩
          obtain ⟨P, hPm, i, hi⟩ := hP (X ∩ T) inter_subset_right hB
          set g := σ ^ i with hg
          have hY : g⁻¹ • X ∩ T = P := by
            have : g⁻¹ • T = T := by
              conv_lhs => rw [← hTpow i]
              rw [← hg, inv_smul_smul]
            rw [← this, ← smul_finset_inter, ← hi, inv_smul_smul]
          rw [mem_iff_inv_smul_mem (smul_pow_fixed hF.2.1 i) X,
            mem_iff_inv_smul_mem (smul_pow_fixed hG.2.1 i) X]
          have := congrArg (fun f => g⁻¹ • X ∈ f ⟨P, hPm⟩) h
          simpa [φ, hY] using this
    _ = ∏ P : Pats, (S P).card := Fintype.card_piFinset S
    _ ≤ ∏ _P : Pats, N (Fintype.card α - T.card) := Finset.prod_le_prod' (fun P _ => hS P)
    _ = N (Fintype.card α - T.card) ^ Pats.card := by
        rw [Finset.prod_const, card_univ, Fintype.card_coe]

omit [Fintype α] in
lemma eq_of_subset_three {Q S : Finset α} {a b c : α} (hQ : Q ⊆ {a, b, c}) (hS : S ⊆ {a, b, c})
    (ha : a ∈ Q ↔ a ∈ S) (hb : b ∈ Q ↔ b ∈ S) (hc : c ∈ Q ↔ c ∈ S) : Q = S := by
  have key : ∀ {U V : Finset α}, U ⊆ {a, b, c} → (a ∈ U → a ∈ V) → (b ∈ U → b ∈ V) →
      (c ∈ U → c ∈ V) → U ⊆ V := by
    intro U V hU h1 h2 h3 x hx
    rcases mem_insert.1 (hU hx) with rfl | hx'
    · exact h1 hx
    rcases mem_insert.1 hx' with rfl | hx''
    · exact h2 hx
    rw [mem_singleton.1 hx''] at hx ⊢; exact h3 hx
  exact Subset.antisymm (key hQ ha.1 hb.1 hc.1) (key hS ha.2 hb.2 hc.2)

omit [DecidableEq α] [Fintype α] in
lemma one_le_N (n : ℕ) : 1 ≤ N n := by
  unfold N
  exact card_pos.2 ⟨∅, by simp [ICFam, InterClosed]⟩

theorem card_fixed_swap_dep_le {a b c : α} (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) :
    ((ICFam α).filter (fun F => Equiv.swap a b • F = F ∧
        ∀ X ∈ F, ¬ (a ∈ X ∩ {a, b, c} ∧ b ∈ X ∩ {a, b, c} ∧ c ∉ X ∩ {a, b, c}))).card ≤
      N (Fintype.card α - 3) ^ 5 := by
  set τ := Equiv.swap a b with hτ
  have hT3 : ({a, b, c} : Finset α).card = 3 := by
    rw [card_insert_of_notMem, card_pair hcb.symm]
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨hab, Ne.symm hca⟩
  have hτa : τ a = b := Equiv.swap_apply_left a b
  have hτc : τ c = c := Equiv.swap_apply_of_ne_of_ne hca hcb
  have hfix : ∀ x, x ∉ ({a, b, c} : Finset α) → τ x = x := by
    intro x hx
    simp only [mem_insert, mem_singleton, not_or] at hx
    exact Equiv.swap_apply_of_ne_of_ne hx.1 hx.2.1
  set Pats : Finset (Finset α) := {∅, {c}, {a}, {a, c}, {a, b, c}} with hPats
  have hPc : Pats.card ≤ 5 := by
    rw [hPats]
    have h1 := card_insert_le (∅ : Finset α) ({{c}, {a}, {a, c}, {a, b, c}} : Finset (Finset α))
    have h2 := card_insert_le ({c} : Finset α) ({{a}, {a, c}, {a, b, c}} : Finset (Finset α))
    have h3 := card_insert_le ({a} : Finset α) ({{a, c}, {a, b, c}} : Finset (Finset α))
    have h4 := card_insert_le ({a, c} : Finset α) ({{a, b, c}} : Finset (Finset α))
    have h5 := card_singleton ({a, b, c} : Finset α)
    omega
  have sub_c : ({c} : Finset α) ⊆ {a, b, c} := by intro x hx; rw [mem_singleton.1 hx]; simp
  have sub_a : ({a} : Finset α) ⊆ {a, b, c} := by intro x hx; rw [mem_singleton.1 hx]; simp
  have sub_b : ({b} : Finset α) ⊆ {a, b, c} := by intro x hx; rw [mem_singleton.1 hx]; simp
  have sub_ac : ({a, c} : Finset α) ⊆ {a, b, c} := by
    intro x hx; rcases mem_insert.1 hx with rfl | hx
    · simp
    · rw [mem_singleton.1 hx]; simp
  have sub_bc : ({b, c} : Finset α) ⊆ {a, b, c} := by
    intro x hx; rcases mem_insert.1 hx with rfl | hx
    · simp
    · rw [mem_singleton.1 hx]; simp
  have hτac : τ • ({a, c} : Finset α) = {b, c} := by
    rw [smul_finset_insert, smul_finset_singleton, Equiv.Perm.smul_def, Equiv.Perm.smul_def, hτa, hτc]
  have hτa' : τ • ({a} : Finset α) = {b} := by
    rw [smul_finset_singleton, Equiv.Perm.smul_def, hτa]
  have m1 : ({a, b, c} : Finset α) ∈ Pats := by simp [hPats]
  have m2 : ({a, c} : Finset α) ∈ Pats := by simp [hPats]
  have m3 : ({a} : Finset α) ∈ Pats := by simp [hPats]
  have m4 : ({c} : Finset α) ∈ Pats := by simp [hPats]
  have m5 : (∅ : Finset α) ∈ Pats := by simp [hPats]
  have hP : ∀ Q ⊆ ({a, b, c} : Finset α), ¬ (a ∈ Q ∧ b ∈ Q ∧ c ∉ Q) →
      ∃ P ∈ Pats, ∃ i : ℕ, (τ ^ i) • P = Q := by
    intro Q hQ hB
    by_cases ha : a ∈ Q <;> by_cases hb : b ∈ Q <;> by_cases hc : c ∈ Q
    · refine ⟨_, m1, 0, ?_⟩
      rw [pow_zero, one_smul]
      exact (eq_of_subset_three hQ (Subset.refl _) (by simp [ha]) (by simp [hb]) (by simp [hc])).symm
    · exact absurd ⟨ha, hb, hc⟩ hB
    · refine ⟨_, m2, 0, ?_⟩
      rw [pow_zero, one_smul]
      exact (eq_of_subset_three hQ sub_ac (by simp [ha]) (by simp [hb, hab.symm, hcb.symm])
        (by simp [hc])).symm
    · refine ⟨_, m3, 0, ?_⟩
      rw [pow_zero, one_smul]
      exact (eq_of_subset_three hQ sub_a (by simp [ha]) (by simp [hb, hab.symm])
        (by simp [hc, hca])).symm
    · refine ⟨_, m2, 1, ?_⟩
      rw [pow_one, hτac]
      exact (eq_of_subset_three hQ sub_bc (by simp [ha, hab, Ne.symm hca]) (by simp [hb])
        (by simp [hc])).symm
    · refine ⟨_, m3, 1, ?_⟩
      rw [pow_one, hτa']
      exact (eq_of_subset_three hQ sub_b (by simp [ha, hab]) (by simp [hb]) (by simp [hc, hcb])).symm
    · refine ⟨_, m4, 0, ?_⟩
      rw [pow_zero, one_smul]
      exact (eq_of_subset_three hQ sub_c (by simp [ha, Ne.symm hca]) (by simp [hb, Ne.symm hcb])
        (by simp [hc])).symm
    · refine ⟨_, m5, 0, ?_⟩
      rw [pow_zero, one_smul]
      exact (eq_of_subset_three hQ (empty_subset _) (by simp [ha]) (by simp [hb]) (by simp [hc])).symm
  calc _ ≤ N (Fintype.card α - ({a, b, c} : Finset α).card) ^ Pats.card :=
        card_fixed_le_slices_bad τ {a, b, c} hfix (fun Q => a ∈ Q ∧ b ∈ Q ∧ c ∉ Q) Pats hP
    _ ≤ N (Fintype.card α - 3) ^ 5 := by
        rw [hT3]; exact Nat.pow_le_pow_right (one_le_N _) hPc

lemma exists_dep_of_pair_notMem {F : Finset (Finset α)} (hF : IsT1 F) {a b : α}
    (hp : ({a, b} : Finset α) ∉ F) : ∃ c, c ≠ a ∧ c ≠ b ∧ ∀ X ∈ F, a ∈ X → b ∈ X → c ∈ X := by
  set S := F.filter (fun X => a ∈ X ∧ b ∈ X) with hSdef
  have hZ : S.inf id ∈ F := inf_mem_of_interClosed hF.1 hF.2.1 S (filter_subset _ _)
  have hab' : ({a, b} : Finset α) ⊆ S.inf id := by
    intro x hx
    refine Finset.inf_induction (p := (x ∈ ·)) (mem_univ x) ?_ ?_
    · intro X hX Y hY; exact mem_inter.2 ⟨hX, hY⟩
    · intro X hX
      have := (mem_filter.1 hX).2
      rcases mem_insert.1 hx with rfl | hx
      · exact this.1
      · rw [mem_singleton.1 hx]; exact this.2
  have hne : S.inf id ≠ {a, b} := fun h => hp (h ▸ hZ)
  obtain ⟨c, hcZ, hcab⟩ : ∃ c ∈ S.inf id, c ∉ ({a, b} : Finset α) := by
    by_contra hall
    push Not at hall
    exact hne (Subset.antisymm (fun c hc => hall c hc) hab')
  refine ⟨c, fun h => hcab (by rw [h]; exact mem_insert_self a {b}),
    fun h => hcab (by rw [h]; exact mem_insert_of_mem (mem_singleton_self b)), ?_⟩
  intro X hX haX hbX
  exact Finset.inf_le (f := id) (mem_filter.2 ⟨hX, haX, hbX⟩) hcZ

/-- **Theorem I″** (finite form). -/
theorem card_fixed_swap_le_I2 (a b : α) (hab : a ≠ b) :
    ((T1Fam α).filter (fun F => Equiv.swap a b • F = F)).card ≤
      (EFam a b).card + (Fintype.card α - 2) * N (Fintype.card α - 3) ^ 5 := by
  set τ := Equiv.swap a b with hτ
  have key_a : ∀ X : Finset α, a ∈ τ⁻¹ • X ↔ b ∈ X := by
    intro X; rw [mem_inv_smul_finset_iff, Equiv.Perm.smul_def, hτ, Equiv.swap_apply_left]
  rw [← card_filter_add_card_filter_not (fun F => ({a, b} : Finset α) ∈ F)]
  apply add_le_add
  · -- case `{a, b} ∈ F`: as in `card_fixed_swap_le`
    refine card_le_card_of_injOn (fun F => F.filter (fun X => a ∈ X → b ∈ X)) ?_ ?_
    · intro F hF
      simp only [coe_filter, Set.mem_ofPred_eq, T1Fam, mem_filter, mem_univ, true_and] at hF
      obtain ⟨⟨⟨hi, hu, he, hs⟩, -⟩, hpair⟩ := hF
      simp only [mem_coe, EFam, mem_filter, mem_univ, true_and]
      refine ⟨?_, ⟨hu, by simp⟩, ⟨he, by simp⟩, ?_, ?_, ⟨hpair, by simp⟩⟩
      · exact interClosed_filter hi _ (fun X Y hX hY h =>
          mem_inter.2 ⟨hX (mem_inter.1 h).1, hY (mem_inter.1 h).2⟩)
      · intro z hz
        refine ⟨hs z, fun h => absurd (mem_singleton.1 h) (Ne.symm hz)⟩
      · rintro ⟨-, h⟩
        exact hab (mem_singleton.1 (h (mem_singleton_self a))).symm
    · intro F hF F' hF' h
      simp only [coe_filter, Set.mem_ofPred_eq, T1Fam, mem_filter, mem_univ, true_and] at hF hF'
      have hinv := hF.1.2
      have hinv' := hF'.1.2
      ext X
      by_cases hX : a ∈ X → b ∈ X
      · have h2 : (a ∈ X → b ∈ X) → (X ∈ F ↔ X ∈ F') := by simpa using congrArg (X ∈ ·) h
        exact h2 hX
      · have hY : a ∈ τ⁻¹ • X → b ∈ τ⁻¹ • X := by
          intro ha'; exact absurd ((key_a X).1 ha') (fun hb => hX (fun _ => hb))
        rw [mem_iff_inv_smul_mem hinv X, mem_iff_inv_smul_mem hinv' X]
        have h2 : (a ∈ τ⁻¹ • X → b ∈ τ⁻¹ • X) → (τ⁻¹ • X ∈ F ↔ τ⁻¹ • X ∈ F') := by
          simpa using congrArg ((τ⁻¹ • X) ∈ ·) h
        exact h2 hY
  · -- case `{a, b} ∉ F`: some `c` lies in every member containing `a` and `b`
    set D : α → Finset (Finset (Finset α)) := fun c => (ICFam α).filter (fun F => τ • F = F ∧
        ∀ X ∈ F, ¬ (a ∈ X ∩ {a, b, c} ∧ b ∈ X ∩ {a, b, c} ∧ c ∉ X ∩ {a, b, c})) with hD
    have hsub : ((T1Fam α).filter (fun F => τ • F = F)).filter
        (fun F => ¬ ({a, b} : Finset α) ∈ F) ⊆ ((univ : Finset α) \ {a, b}).biUnion D := by
      intro F hF
      simp only [T1Fam, mem_filter, mem_univ, true_and] at hF
      obtain ⟨c, hca, hcb, hc⟩ := exists_dep_of_pair_notMem hF.1.1 hF.2
      refine mem_biUnion.2 ⟨c, by simp [hca, hcb], ?_⟩
      simp only [hD, ICFam, mem_filter, mem_univ, true_and]
      refine ⟨hF.1.1.1, hF.1.2, fun X hX h => ?_⟩
      exact h.2.2 (mem_inter.2 ⟨hc X hX (mem_inter.1 h.1).1 (mem_inter.1 h.2.1).1, by simp⟩)
    calc _ ≤ (((univ : Finset α) \ {a, b}).biUnion D).card := card_le_card hsub
      _ ≤ ∑ c ∈ (univ : Finset α) \ {a, b}, (D c).card := card_biUnion_le
      _ ≤ ∑ _c ∈ (univ : Finset α) \ {a, b}, N (Fintype.card α - 3) ^ 5 := by
          refine sum_le_sum fun c hc => ?_
          simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at hc
          exact card_fixed_swap_dep_le hab hc.1 hc.2
      _ = (Fintype.card α - 2) * N (Fintype.card α - 3) ^ 5 := by
          rw [sum_const, smul_eq_mul, card_sdiff_of_subset (subset_univ _), card_univ, card_pair hab]

end caseTwo


end Davis
