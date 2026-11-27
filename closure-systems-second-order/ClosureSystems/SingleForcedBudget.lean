import ClosureSystems.PoolRankEntropySum

/-! A site can be a head and a tail in the same realization. After the
fair fill, its entire outgoing charge, with any light-hub surcharge,
fits under its single forced-site bit. -/
open Finset Real SplitEntropy FarStarEntropy OrderedWindowEntropy ForcedFibres BlockIndependent
open PoolEntropyRanks PoolRankEntropySum
open scoped Classical
namespace SingleForcedBudget
variable {α : Type} [Fintype α] [DecidableEq α]

lemma price {x y : ℝ} (cap : x+y≤1) (far : y≤3/8) : nearFee x+y≤1 := by
  unfold nearFee; split <;> rename_i h
  · linarith [h.2]
  · linarith

theorem forced (C : Family α) (x y : Site α → ℝ) (cover : ∀ p∈C,x p+y p≤1)
    (small : ∀ p∈C,y p≤3/8) (m : Family α → ℝ) (hm : ∀ T,0 ≤ m T) :
    (∑ T,m T*(∑ p∈C,if ForcedAt (irr T) p then nearFee (x p) else 0))+
    (∑ T,m T*(∑ p∈C,if ForcedAt (irr T) p then y p else 0)) ≤
    ∑ T,m T*(#(forcedSites C (irr T)):ℝ) := by
  rw [← sum_add_distrib]; apply sum_le_sum; intro T _; rw [← mul_add,← sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (hm T)
  have count : (#(forcedSites C (irr T)):ℝ)=∑ p∈C,if ForcedAt (irr T) p then (1:ℝ) else 0 := by
    rw [← sum_filter]; simp [forcedSites]
  rw [count]; apply sum_le_sum; intro p hp
  by_cases h : ForcedAt (irr T) p <;> simp [h,price (cover p hp) (small p hp)]

lemma add_weights {I A : Type} [Fintype A] (x : I → A → Bool) (b c : I → ℝ) (is : List I) (m : A → ℝ) :
    ordered x (fun i => b i+c i) is m=ordered x b is m+ordered x c is m := by
  induction is generalizing m with
  | nil => simp [ordered]
  | cons i is ih => simp only [ordered,ih]; ring

theorem split (C : Family α) (f : Site α → Site α → ℝ) (is : List (Site α)) (m : Family α → ℝ) :
    ordered (fun q (T : Family α) => decide (q∈T)) (fun _ => 1) is m=
    ordered (fun q (T : Family α) => decide (q∈T)) (fun q => 1-inc C f q) is m+
    ∑ p∈C, ordered (fun q (T : Family α) => decide (q∈T)) (f p) is m := by
  let x := fun q (T : Family α) => decide (q∈T)
  rw [← weights_sum,← add_weights]
  congr 1; funext q; unfold inc; ring

theorem slack (C : Family α) (a f : Site α → Site α → ℝ) :
    (∑ q∈C,(1-inc C f q-inc C a q))=(#C:ℝ)-(∑ p∈C,∑ q∈C,(a p q+f p q)) := by
  simp only [inc,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]
  rw [sum_comm (f:=fun q p => f p q),sum_comm (f:=fun q p => a p q)]; ring

end SingleForcedBudget
