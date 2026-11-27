import ClosureSystems.BlockFactor

/-!
# The block sum counts intersection-independent families (identity I1, the direction used)

Plain reading. `α` is a finite ground set (`n = |α|`), `m` a level and `L ≥ 0`. The *window* is the
family of sets of size in `[m, m + L]`. A family `A` is *intersection-independent* if no member is the
intersection of a nonempty collection of other members.

Main theorem (`block_le_independent`):

    2^{C(n,m)} · Ob α m L ≤ #{A ⊆ window : A intersection-independent},

where `Ob α m L = Σ_{V ∈ blockFams α m L} 2^{-|forced m V|}` is the project's block sum Ω_{[m+1,m+L]}
(Research/BlockFactor.lean, used by Lemma Θ.1). This is the step "there are 2^K Ω augmented families,
each intersection-independent" of results/four_fifths_block.md, with `K = C(n, m)`: the pool argument of
the one-log proof bounds the right side, and this inequality transfers the bound to `Ob`.

Proof. The map `(V, S) ↦ irr V ∪ S`, for a block family `V` and a set `S` of unforced `m`-sets, is
injective and lands in intersection-independent families of the window.
* `inf_irr`: every member of a finite family is the intersection of the meet-irreducible members
  containing it (so `V` is recovered from `irr V`, using `inf_mem`: intersections of size `> m` of
  members of an upper-closed `V` stay in `V`).
* `inf_forced`: an `m`-set that is an intersection of members of `V` is a pairwise intersection, i.e.
  forced. So an unforced `m`-set is not an intersection of members of `irr V`.
-/

open Finset

namespace BlockIndependent

open G2Product BlockFactor

variable {α : Type*} [DecidableEq α] [Fintype α]

set_option linter.unusedSectionVars false

/-- No member is the intersection of a nonempty collection of other members. -/
def IntInd (A : Finset (Finset α)) : Prop :=
  ∀ X ∈ A, ∀ B ⊆ A, X ∉ B → B.Nonempty → B.inf id ≠ X

instance (A : Finset (Finset α)) : Decidable (IntInd A) := by
  unfold IntInd; infer_instance

/-- Members strictly above `X`. -/
def above (V : Finset (Finset α)) (X : Finset α) : Finset (Finset α) := V.filter (fun Y => X ⊂ Y)

/-- Meet-irreducible members: not the intersection of the members strictly above. -/
def irr (V : Finset (Finset α)) : Finset (Finset α) :=
  V.filter (fun X => above V X = ∅ ∨ (above V X).inf id ≠ X)

lemma irr_subset (V : Finset (Finset α)) : irr V ⊆ V := filter_subset _ _

lemma subset_inf_of_forall {B : Finset (Finset α)} {X : Finset α} (h : ∀ Y ∈ B, X ⊆ Y) :
    X ⊆ B.inf id := by
  rw [Finset.le_inf_iff]; exact h

lemma inf_subset_of_mem {B : Finset (Finset α)} {Y : Finset α} (h : Y ∈ B) : B.inf id ⊆ Y :=
  Finset.inf_le (f := id) h

/-- **Every member is the intersection of the irreducibles containing it.** -/
theorem inf_irr (V : Finset (Finset α)) :
    ∀ X ∈ V, ((irr V).filter (fun I => X ⊆ I)).Nonempty ∧
      ((irr V).filter (fun I => X ⊆ I)).inf id = X := by
  -- strong induction on n - |X|
  suffices h : ∀ k, ∀ X ∈ V, Fintype.card α - #X = k →
      ((irr V).filter (fun I => X ⊆ I)).Nonempty ∧ ((irr V).filter (fun I => X ⊆ I)).inf id = X by
    intro X hX; exact h _ X hX rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro X hX hk
    by_cases hirr : X ∈ irr V
    · refine ⟨⟨X, mem_filter.mpr ⟨hirr, Subset.refl X⟩⟩, ?_⟩
      apply Subset.antisymm
      · exact inf_subset_of_mem (mem_filter.mpr ⟨hirr, Subset.refl X⟩)
      · exact subset_inf_of_forall (fun Y hY => (mem_filter.mp hY).2)
    · -- X is the intersection of the members strictly above it
      have hnot : above V X ≠ ∅ ∧ (above V X).inf id = X := by
        simp only [irr, mem_filter, not_and, not_or, not_not] at hirr
        exact hirr hX
      obtain ⟨hne, heq⟩ := hnot
      have hab : ∀ Y ∈ above V X, ((irr V).filter (fun I => Y ⊆ I)).Nonempty ∧
          ((irr V).filter (fun I => Y ⊆ I)).inf id = Y := by
        intro Y hY
        simp only [above, mem_filter] at hY
        have hlt : #X < #Y := card_lt_card hY.2
        have hYle : #Y ≤ Fintype.card α := card_le_univ Y
        exact ih (Fintype.card α - #Y) (by omega) Y hY.1 rfl
      obtain ⟨Y₀, hY₀⟩ := nonempty_iff_ne_empty.mpr hne
      refine ⟨?_, ?_⟩
      · obtain ⟨I, hI⟩ := (hab Y₀ hY₀).1
        simp only [mem_filter] at hI
        simp only [above, mem_filter] at hY₀
        exact ⟨I, mem_filter.mpr ⟨hI.1, hY₀.2.1.trans hI.2⟩⟩
      · apply Subset.antisymm
        · -- the irreducibles containing X lie below every member above X
          conv_rhs => rw [← heq]
          apply subset_inf_of_forall
          intro Y hY
          rw [← (hab Y hY).2]
          apply subset_inf_of_forall
          intro I hI
          simp only [mem_filter] at hI
          apply inf_subset_of_mem
          simp only [above, mem_filter] at hY
          exact mem_filter.mpr ⟨hI.1, hY.2.1.trans hI.2⟩
        · exact subset_inf_of_forall (fun I hI => (mem_filter.mp hI).2)

/-- Intersections of size `> m` of members of an upper-closed family stay in it. -/
theorem inf_mem {m : ℕ} {V : Finset (Finset α)} (hV : UpperClosed m V) :
    ∀ B : Finset (Finset α), B ⊆ V → B.Nonempty → m < #(B.inf id) → B.inf id ∈ V := by
  intro B
  induction B using Finset.induction_on with
  | empty => intro _ h; exact absurd h (by simp)
  | insert Y B hYB ih =>
    intro hsub _ hcard
    rw [inf_insert] at hcard ⊢
    by_cases hB : B.Nonempty
    · have hBV : B ⊆ V := (subset_insert Y B).trans hsub
      have hYV : Y ∈ V := hsub (mem_insert_self Y B)
      have hcB : m < #(B.inf id) :=
        lt_of_lt_of_le hcard (card_le_card (inf_le_right))
      exact hV Y hYV _ (ih hBV hB hcB) hcard
    · rw [not_nonempty_iff_eq_empty.mp hB, inf_empty]
      simp only [id, inf_top_eq] at hcard ⊢
      exact hsub (mem_insert_self Y B)

/-- An `m`-set that is an intersection of members of an upper-closed family of sets of size `> m` is a
pairwise intersection, i.e. forced. -/
theorem inf_forced {m : ℕ} {V : Finset (Finset α)} (hV : UpperClosed m V)
    (hbig : ∀ X ∈ V, m < #X) :
    ∀ B : Finset (Finset α), B ⊆ V → B.Nonempty → #(B.inf id) = m → B.inf id ∈ forced m V := by
  intro B
  induction B using Finset.induction_on with
  | empty => intro _ h; exact absurd h (by simp)
  | insert Y B hYB ih =>
    intro hsub _ hcard
    have hYV : Y ∈ V := hsub (mem_insert_self Y B)
    have hBV : B ⊆ V := (subset_insert Y B).trans hsub
    rw [inf_insert] at hcard ⊢
    by_cases hB : B.Nonempty
    · simp only [id_eq] at hcard ⊢
      rcases Nat.lt_or_ge m #(B.inf id) with hlt | hge
      · -- B.inf id is a member; the intersection with Y is forced
        have hmem := inf_mem hV B hBV hB hlt
        simp only [forced, mem_filter, mem_image, mem_product]
        exact ⟨⟨(Y, B.inf id), ⟨hYV, hmem⟩, rfl⟩, hcard⟩
      · -- B.inf id has size m, so equals the intersection
        have hsub' : Y ⊓ B.inf id ⊆ B.inf id := inf_le_right
        have hcB : #(B.inf id) = m := by
          have := card_le_card hsub'; omega
        have heq : Y ⊓ B.inf id = B.inf id :=
          eq_of_subset_of_card_le hsub' (by simp only [hcard, hcB, le_refl])
        rw [heq]; exact ih hBV hB hcB
    · rw [not_nonempty_iff_eq_empty.mp hB, inf_empty] at hcard
      simp only [id_eq, inf_top_eq] at hcard
      exact absurd hcard (ne_of_gt (hbig Y hYV))

/-- The window: sets of size in `[m, m + L]`. -/
def window (m L : ℕ) : Finset (Finset α) :=
  (univ : Finset (Finset α)).filter (fun X => m ≤ #X ∧ #X ≤ m + L)

/-- **The augmented families are intersection-independent.** -/
theorem augmented_independent {m L : ℕ} {V S : Finset (Finset α)} (hV : V ∈ blockFams α m L)
    (hS : S ⊆ powersetCard m univ \ forced m V) : IntInd (irr V ∪ S) := by
  simp only [blockFams, upperFams, mem_filter, mem_univ, true_and] at hV
  obtain ⟨⟨hbig, hUC⟩, _⟩ := hV
  have hSm : ∀ Z ∈ S, #Z = m := fun Z hZ => (mem_powersetCard.mp (mem_sdiff.mp (hS hZ)).1).2
  have hSf : ∀ Z ∈ S, Z ∉ forced m V := fun Z hZ => (mem_sdiff.mp (hS hZ)).2
  intro X hX B hB hXB hBne hinf
  have hcont : ∀ Y ∈ B, X ⊆ Y := fun Y hY => hinf ▸ inf_subset_of_mem hY
  have hstrict : ∀ Y ∈ B, X ⊂ Y := by
    intro Y hY
    rw [ssubset_iff_subset_ne]
    exact ⟨hcont Y hY, fun h => hXB (h ▸ hY)⟩
  -- every member of B is irreducible: a member of S cannot strictly contain anything of size ≥ m
  have hsizeX : m ≤ #X := by
    rcases mem_union.mp hX with h | h
    · exact (hbig X (irr_subset V h)).le
    · exact (hSm X h).ge
  have hBirr : B ⊆ irr V := by
    intro Y hY
    rcases mem_union.mp (hB hY) with h | h
    · exact h
    · exfalso
      have := card_lt_card (hstrict Y hY)
      rw [hSm Y h] at this; omega
  rcases mem_union.mp hX with hXi | hXS
  · -- X irreducible, but it is the intersection of the members strictly above it
    have hXV := irr_subset V hXi
    have hBab : B ⊆ above V X := by
      intro Y hY
      simp only [above, mem_filter]
      exact ⟨irr_subset V (hBirr hY), hstrict Y hY⟩
    have habove_inf : (above V X).inf id = X := by
      apply Subset.antisymm
      · conv_rhs => rw [← hinf]
        apply subset_inf_of_forall
        intro Y hY
        exact inf_subset_of_mem (hBab hY)
      · exact subset_inf_of_forall (fun Y hY => (mem_filter.mp hY).2.1)
    have hne : above V X ≠ ∅ := by
      obtain ⟨Y, hY⟩ := hBne; exact nonempty_iff_ne_empty.mp ⟨Y, hBab hY⟩
    simp only [irr, mem_filter] at hXi
    rcases hXi.2 with h | h
    · exact hne h
    · exact h habove_inf
  · -- X an unforced m-set, but it is an intersection of members of V
    have hforced := inf_forced hUC hbig B ((hBirr).trans (irr_subset V)) hBne
      (by rw [hinf]; exact hSm X hXS)
    rw [hinf] at hforced
    exact hSf X hXS hforced

/-- **The block sum is at most the number of intersection-independent families of the window.** -/
theorem block_le_independent (m L : ℕ) :
    (2 : ℝ) ^ ((Fintype.card α).choose m) * Ob α m L ≤
      #((window (α := α) m L).powerset.filter IntInd) := by
  -- the pairs (V, S)
  let P : Finset (Σ _ : Finset (Finset α), Finset (Finset α)) :=
    (blockFams α m L).sigma (fun V => (powersetCard m univ \ forced m V).powerset)
  have hcount : (#P : ℝ) = (2 : ℝ) ^ ((Fintype.card α).choose m) * Ob α m L := by
    simp only [P, card_sigma, card_powerset]
    push_cast
    unfold Ob wt
    rw [mul_sum]
    apply sum_congr rfl; intro V hV
    have hfsub : forced m V ⊆ powersetCard m (univ : Finset α) := by
      intro Z hZ; rw [mem_powersetCard]; exact ⟨subset_univ Z, card_of_mem_forced hZ⟩
    rw [card_sdiff_of_subset hfsub, card_powersetCard, card_univ]
    have hle : #(forced m V) ≤ (Fintype.card α).choose m := by
      have := card_le_card hfsub; rwa [card_powersetCard, card_univ] at this
    rw [pow_sub₀ _ (by norm_num) hle, one_div, inv_pow]
  rw [← hcount]
  have hinj : Set.InjOn (fun p : Σ _ : Finset (Finset α), Finset (Finset α) => irr p.1 ∪ p.2)
      (P : Set (Σ _ : Finset (Finset α), Finset (Finset α))) := by
    rintro ⟨V, S⟩ hp ⟨V', S'⟩ hp' heq
    simp only [P, coe_sigma, Set.mem_sigma_iff, mem_coe, mem_powerset] at hp hp'
    simp only at heq
    have hV := hp.1; have hV' := hp'.1
    simp only [blockFams, upperFams, mem_filter, mem_univ, true_and] at hV hV'
    have hSm : ∀ Z ∈ S, #Z = m := fun Z hZ => (mem_powersetCard.mp (mem_sdiff.mp (hp.2 hZ)).1).2
    have hSm' : ∀ Z ∈ S', #Z = m :=
      fun Z hZ => (mem_powersetCard.mp (mem_sdiff.mp (hp'.2 hZ)).1).2
    -- split by size
    have hS : S = (irr V ∪ S).filter (fun Z => #Z = m) := by
      ext Z; simp only [mem_filter, mem_union]
      constructor
      · intro h; exact ⟨Or.inr h, hSm Z h⟩
      · rintro ⟨h | h, hc⟩
        · exfalso; have := hV.1.1 Z (irr_subset V h); omega
        · exact h
    have hS' : S' = (irr V' ∪ S').filter (fun Z => #Z = m) := by
      ext Z; simp only [mem_filter, mem_union]
      constructor
      · intro h; exact ⟨Or.inr h, hSm' Z h⟩
      · rintro ⟨h | h, hc⟩
        · exfalso; have := hV'.1.1 Z (irr_subset V' h); omega
        · exact h
    have hI : irr V = (irr V ∪ S).filter (fun Z => m < #Z) := by
      ext Z; simp only [mem_filter, mem_union]
      constructor
      · intro h; exact ⟨Or.inl h, hV.1.1 Z (irr_subset V h)⟩
      · rintro ⟨h | h, hc⟩
        · exact h
        · exfalso; have := hSm Z h; omega
    have hI' : irr V' = (irr V' ∪ S').filter (fun Z => m < #Z) := by
      ext Z; simp only [mem_filter, mem_union]
      constructor
      · intro h; exact ⟨Or.inl h, hV'.1.1 Z (irr_subset V' h)⟩
      · rintro ⟨h | h, hc⟩
        · exact h
        · exfalso; have := hSm' Z h; omega
    have hSS : S = S' := by rw [hS, hS', heq]
    have hII : irr V = irr V' := by rw [hI, hI', heq]
    -- V is recovered from irr V
    have hrec : ∀ W : Finset (Finset α), (∀ X ∈ W, m < #X) → UpperClosed m W →
        W = (univ : Finset (Finset α)).filter (fun X => m < #X ∧
          ((irr W).filter (fun I => X ⊆ I)).Nonempty ∧
          ((irr W).filter (fun I => X ⊆ I)).inf id = X) := by
      intro W hbig hUC
      ext X; simp only [mem_filter, mem_univ, true_and]
      constructor
      · intro hX; exact ⟨hbig X hX, inf_irr W X hX⟩
      · rintro ⟨hc, hne, heqX⟩
        have := inf_mem hUC ((irr W).filter (fun I => X ⊆ I))
          ((filter_subset _ _).trans (irr_subset W)) hne (by rw [heqX]; exact hc)
        rwa [heqX] at this
    have hVV : V = V' := by
      rw [hrec V hV.1.1 hV.1.2, hrec V' hV'.1.1 hV'.1.2, hII]
    subst hVV; subst hSS; rfl
  have hmaps : ∀ p ∈ P, irr p.1 ∪ p.2 ∈ (window (α := α) m L).powerset.filter IntInd := by
    rintro ⟨V, S⟩ hp
    simp only [P, mem_sigma, mem_powerset] at hp
    rw [mem_filter, mem_powerset]
    refine ⟨?_, augmented_independent hp.1 hp.2⟩
    intro X hX
    have hV := hp.1
    simp only [blockFams, upperFams, mem_filter, mem_univ, true_and] at hV
    simp only [window, mem_filter, mem_univ, true_and]
    rcases mem_union.mp hX with h | h
    · have := hV.1.1 X (irr_subset V h); have := hV.2 X (irr_subset V h); omega
    · have := (mem_powersetCard.mp (mem_sdiff.mp (hp.2 h)).1).2; omega
  exact_mod_cast card_le_card_of_injOn _ hmaps hinj

end BlockIndependent

