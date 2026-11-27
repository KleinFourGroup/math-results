import ClosureSystems.OrderedWindowEntropy

/-! Averaging the local weights gives exactly the global weights at every
upper site, even for arbitrary partial Boolean rows and zero incidence weights. -/
open Finset Real FarStarEntropy OrderedWindowEntropy SplitEntropy
open scoped Classical
namespace WindowCoverWeights
variable {α A : Type*} [Fintype α] [DecidableEq α] [Fintype A]
variable (P Q : Finset (Finset α)) (w : P → Q → ℝ)

def windows (α : Type*) [Fintype α] [DecidableEq α] (l : ℕ) := (univ : Finset α).powersetCard l
noncomputable def localWeight (slack : Q → ℝ) (ρ : ℝ) (U : Finset α) (q : Q) :=
  slack q+ρ*(∑ p, if U⊆p.val then w p q else 0)

lemma below (l : ℕ) (q : Finset α) :
    (windows α l).filter (fun U => U⊆q)=q.powersetCard l := by
  ext U; simp [windows,mem_powersetCard,and_comm]
lemma weighted_windows (l : ℕ) (q : Finset α) (v : ℝ) :
    (∑ U ∈ windows α l, if U⊆q then v else 0)=((#q).choose l:ℝ)*v := by
  rw [← sum_filter,below,sum_const,card_powersetCard,nsmul_eq_mul]

theorem exactWeights {r l : ℕ} (rp : ∀ p ∈ P, #p=r) (rq : ∀ q ∈ Q, #q=r+1)
    (edge : ∀ p q, w p q≠0 → p.val⊆q.val) (slack : Q → ℝ) {ρ : ℝ}
    (ratio : ρ*(r.choose l:ℝ)=((r+1).choose l:ℝ)) (q : Q) :
    (∑ U ∈ windows α l, if U⊆q.val then localWeight P Q w slack ρ U q else 0)=
      ((r+1).choose l:ℝ)*(slack q+∑ p, w p q) := by
  have term (U : Finset α) :
      (if U⊆q.val then localWeight P Q w slack ρ U q else 0)=
      (if U⊆q.val then slack q else 0)+ρ*(∑ p, if U⊆p.val then w p q else 0) := by
    by_cases sub : U⊆q.val
    · simp [sub,localWeight]
    · have zero (p : P) : (if U⊆p.val then w p q else 0)=0 := by
        by_cases h : U⊆p.val
        · rw [if_pos h]; by_contra ne; exact sub (h.trans (edge p q ne))
        · simp [h]
      simp [sub,zero]
  simp_rw [term]
  rw [sum_add_distrib,weighted_windows,rq q q.property,← mul_sum,sum_comm]
  simp_rw [weighted_windows]
  have sz (p : P) : (#p.val).choose l = r.choose l := by rw [rp _ p.property]
  simp_rw [sz]; rw [← mul_sum,← mul_assoc,ratio,mul_add]

theorem entropy {r l : ℕ} (rp : ∀ p ∈ P, #p=r) (rq : ∀ q ∈ Q, #q=r+1)
    (edge : ∀ p q, w p q≠0 → p.val⊆q.val) (hw : ∀ p q, 0 ≤ w p q)
    (slack : Q → ℝ) (hs : ∀ q, 0 ≤ slack q) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (ratio : ρ*(r.choose l:ℝ)=((r+1).choose l:ℝ)) (x : Q → A → Bool)
    (is : List Q) (m : A → ℝ) (hm : ∀ a, 0 ≤ m a) :
    ((r+1).choose l:ℝ)*ordered x (fun q => slack q+∑ p, w p q) is m ≤
     ∑ U ∈ windows α l, ordered x (localWeight P Q w slack ρ U) (is.filter (fun q => decide (U⊆q.val))) m := by
  refine cover (windows α l) (fun U (q : Q) => decide (U⊆q.val))
    (localWeight P Q w slack ρ) ?_ (fun q => slack q+∑ p, w p q) _ ?_ x is m hm
  · intro U q
    exact add_nonneg (hs q) (mul_nonneg hρ (sum_nonneg (fun p _ => by split <;> simp [hw])))
  · intro q; simpa only [decide_eq_true_eq] using exactWeights P Q w rp rq edge slack ratio q

end WindowCoverWeights
