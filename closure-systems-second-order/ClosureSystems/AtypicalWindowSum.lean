import ClosureSystems.WeightedBooleanFacets

/-! Sum atypical counts across all Boolean windows of an actual partial
upper rank, using the bijection from a window to its exposed complement. -/
open Finset Real WindowCoverWeights WindowFacetWeights WeightedBooleanFacets
open scoped Classical
namespace AtypicalWindowSum
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (P Q : Finset (Finset α)) (w : P → Q → ℝ)

theorem atSite {r l s : ℕ} (rp : ∀ p∈P, #p=r) (rq : ∀ q∈Q, #q=r+1) (rank : l+s=r+1)
    (edge : ∀ p q, w p q≠0 → p.val⊆q.val) (hw : ∀ p q, 0 ≤ w p q) {B : ℝ}
    (big : 1 ≤ B) (cap : ∀ p q, ((r+1:ℕ):ℝ)*w p q ≤ B) (inc : ∀ q, (∑ p, w p q) ≤ 1)
    (b : Q → ℝ) (hb : ∀ q, 3/4 ≤ b q) (sp : 0 < s) (small : 2*s^2 ≤ r+1) (q : Q) :
    (#((windows α l).filter (fun U => U⊆q.val ∧
      localWeight P Q w (fun t => b t-∑ p, w p t) (((r+1:ℕ):ℝ)/s) U q < 1/2)):ℝ) ≤
      2*((r+1).choose l:ℝ)*exp (-(s:ℝ)/(64*B^2)) := by
  let f := facet P Q w q
  have nn (x : α) : 0 ≤ f x := by dsimp [f,facet]; split <;> simp [hw]
  have cp (x : α) : (#q.val:ℝ)*f x ≤ B := by
    rw [rq _ q.property]; dsimp [f,facet]; split
    next h => exact cap ⟨_,h⟩ q
    next => simp; linarith
  have full := WeightedBooleanFacets.sum P Q w rp rq edge q ∅ (empty_subset _)
  simp only [sdiff_empty,empty_subset,ite_true] at full
  have d := atypical q.val f nn big (hb q) cp (full.le.trans (inc q)) sp
    (by rw [rq _ q.property]; omega) (by rw [rq _ q.property]; exact small)
  have inj : #((windows α l).filter (fun U => U⊆q.val ∧
      localWeight P Q w (fun t => b t-∑ p, w p t) (((r+1:ℕ):ℝ)/s) U q < 1/2)) ≤
      #((q.val.powersetCard s).filter (fun T => value q.val s f (b q) T < 1/2)) := by
    apply card_le_card_of_injOn (fun U => q.val \ U)
    · intro U hU; obtain ⟨sz,sub,low⟩ := mem_filter.mp hU
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sdiff_subset,?_⟩,?_⟩
      · rw [card_sdiff_of_subset sub,(mem_powersetCard.mp sz).2,rq _ q.property]; omega
      · exact (value_eq P Q w rp rq edge q U sub b) ▸ low
    · intro U hu V hv eq
      have facts := congrArg (fun T => q.val \ T) eq
      simpa only [Finset.sdiff_sdiff_eq_self (mem_filter.mp hu).2.1,Finset.sdiff_sdiff_eq_self (mem_filter.mp hv).2.1] using facts
  have sym : (r+1).choose s=(r+1).choose l := by
    rw [← Nat.choose_symm (show s ≤ r+1 by omega),show r+1-s=l by omega]
  rw [rq _ q.property,sym] at d
  exact (Nat.cast_le.mpr inj).trans d

end AtypicalWindowSum
