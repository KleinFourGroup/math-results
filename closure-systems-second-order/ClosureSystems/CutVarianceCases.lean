import ClosureSystems.RawGapLevel
import ClosureSystems.GoodPivotCredit
import ClosureSystems.PsiSplit

/-! The paper's cutoff average, retaining the actual endpoint on singleton
pivots. At bad pivots its cost is instead bounded by the mass of a positive
bit. Both statements use exactly the variances in RawGapLevel.level. -/
open Finset ChainModel StoppedDyadCharge AcquiredPointLift ChangingWitnesses
open PivotPool PivotCut RawBridgeVariance PsiSplit BadPivotFuture
open scoped Classical
namespace CutVarianceCases
variable {α : Type*} [Fintype α] [DecidableEq α]

noncomputable def sumVar (C : Family α) (lab : Finset α → Option α)
    (b J : ℕ) (v w : Finset α) : ℝ := ∑ x ∈ w\v, var (pJ (F C lab x) b J v)

lemma off (C : Family α) (lab : Finset α → Option α) {x : α} {v : Finset α}
    (hv : x ∉ v) (h : x ∉ W C lab v) (b J : ℕ) :
    var (pJ (F C lab x) b J v)=0 := by
  rw [pJ_zero (F C lab x) b J (fun u hu huv => h (mem_filter.mpr
    ⟨mem_univ _,hv,u,(mem_filter.mp hu).1,huv,(mem_filter.mp hu).2⟩))]
  simp [var]

lemma universal (C : Family α) (lab : Finset α → Option α) (b J : ℕ) (v w : Finset α) :
    sumVar C lab b J v w ≤ #(W C lab v) := by
  unfold sumVar
  calc
    _ ≤ ∑ x ∈ w\v, (if x ∈ W C lab v then (1:ℝ) else 0) := by
      apply sum_le_sum
      intro x hx
      by_cases h : x ∈ W C lab v
      · simp only [h,↓reduceIte]; unfold var
        have hp := pJ_le_one (F C lab x) b J v
        nlinarith [sq_nonneg (pJ (F C lab x) b J v)]
      · simp only [h,↓reduceIte,off C lab (mem_sdiff.mp hx).2 h,le_refl]
    _ ≤ _ := by rw [sum_boole]; exact_mod_cast card_le_card (fun _ h => (mem_filter.mp h).2)

theorem singleton (C : Family α) (lab : Finset α → Option α) {b R : ℕ}
    {v w : Finset α} {x : α} (hv : #v=b) (hW : W C lab v={x})
    (hR : R ≤ b) (Js : Finset ℕ) (hJs : Js ⊆ Icc 1 R) (hne : Js.Nonempty) :
    (∑ J ∈ Js, sumVar C lab b J v w)/(#Js:ℝ) ≤
      if x ∈ w then ((R+#Js:ℝ)/#Js)*(hP C b v + eP C lab b v +
        pJ (F C lab x \ clean (F C lab x) v) b 0 v) +
        pJ (F C lab x \ clean (F C lab x) v) b 0 v else 0 := by
  have outside : x ∉ v := (mem_filter.mp (hW ▸ mem_singleton_self x : x ∈ W C lab v)).2.1
  have singly : ∀ u ∈ C, u ⊆ v → ∀ y, lab u=some y → y ∈ v ∨ y=x := by
    intro u hu huv y hy
    by_cases h : y ∈ v
    · exact Or.inl h
    · exact Or.inr (mem_singleton.mp (hW ▸ (mem_filter.mpr ⟨mem_univ _,h,u,hu,huv,hy⟩ : y ∈ W C lab v)))
  have other (J : ℕ) (y : α) (hy : y ∈ w\v) (hne : y ≠ x) :
      var (pJ (F C lab y) b J v)=0 :=
    off C lab (mem_sdiff.mp hy).2 (by simpa [hW] using hne) b J
  by_cases hx : x ∈ w
  · simp only [hx,↓reduceIte]
    have eq (J : ℕ) : sumVar C lab b J v w=var (pJ (F C lab x) b J v) := by
      unfold sumVar
      exact sum_eq_single x (other J) (fun h => (h (mem_sdiff.mpr ⟨hx,outside⟩)).elim)
    simp only [eq,var]
    have num : (0:ℝ)<#Js := by exact_mod_cast hne.card_pos
    have cut := cut_pivot (F C lab x) hv hR Js hJs
    have eta := eta_le C lab hv singly
    rw [div_le_iff₀ num]
    have replace := mul_le_mul_of_nonneg_left eta (show 0 ≤ (R+#Js:ℝ) by positivity)
    apply cut.trans
    field_simp
    linarith
  · simp only [hx,↓reduceIte]
    have eq (J : ℕ) : sumVar C lab b J v w=0 := by
      apply sum_eq_zero; intro y hy
      exact other J y hy (fun he => hx (he ▸ (mem_sdiff.mp hy).1))
    simp [eq]

noncomputable def badProb (C : Family α) (lab : Finset α → Option α)
    (b H J : ℕ) (v : Finset α) := count (fun τ => pre τ b=v ∧ BadPivotBits.positive C lab b H J τ) /
      count (fun τ => pre τ b=v)

lemma bad_bound (C : Family α) (lab : Finset α → Option α) (b H J : ℕ)
    (v w : Finset α) (hb : bad C b H v) :
    sumVar C lab b J v w ≤ (Fintype.card α:ℝ)*badProb C lab b H J v := by
  have pos : 0 ≤ badProb C lab b H J v := by unfold badProb count; positivity
  unfold sumVar
  calc
    _ ≤ ∑ _x ∈ w\v, badProb C lab b H J v := by
      apply sum_le_sum
      intro x hx
      have leprob : pJ (F C lab x) b J v ≤ badProb C lab b H J v := by
        unfold pJ badProb count
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        apply Nat.cast_le.mpr; apply card_le_card
        intro τ hτ
        obtain ⟨he,hit⟩ := (mem_filter.mp hτ).2
        exact mem_filter.mpr ⟨mem_univ _,he,he ▸ hb,x,he ▸ (mem_sdiff.mp hx).2,
          by unfold bit; exact ite_eq_left_iff.mpr (fun h => (h hit).elim)⟩
      unfold var
      nlinarith [sq_nonneg (pJ (F C lab x) b J v)]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ (w\v)) pos

end CutVarianceCases
