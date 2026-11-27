import ClosureSystems.FilledAdjacentCharge
import ClosureSystems.PoolRankEntropySum

/-! Sum the actual neighboring-rank charges. Every head uses its own row
and every tail can be charged on at most one adjacent row. -/
open Finset SplitEntropy FarStarEntropy ForcedFibres BlockIndependent PoolEntropyRanks
open Real PolynomialWindowScales FilledAdjacentCharge PoolRankEntropySum
open scoped Classical
namespace AllAdjacentCharge
variable {α : Type} [Fintype α] [DecidableEq α]

theorem all_rows (C : Family α) (R : Finset ℕ) (f : Site α → Site α → ℝ) (b : Site α → ℝ) {n B : ℕ}
    (ground : Fintype.card α=n) (b1 : 1≤B) (large : (threshold B)^100≤n)
    (band : ∀ k∈R,n≤3*(k+1) ∧ n≤3*(n-(k+2)) ∧ k+2≤n)
    (cover : ∀ q∈C,#q∈R.image (fun k => k+2))
    (hw : ∀ p∈C,∀ q∈C,0≤f p q) (cap : ∀ p∈C,∀ q∈C,f p q≤(B:ℝ)/n)
    (next : ∀ p∈C,∀ q∈C,f p q≠0 → p⊆q ∧ #q=#p+1)
    (bl : ∀ q∈C,3/4≤b q) (bh : ∀ q∈C,b q≤1) (ih : ∀ q∈C,inc C f q≤b q)
    (oh : ∀ p∈C,out C f p≤1) (is : List (Site α)) (nd : is.Nodup) (full : is.toFinset=C)
    (m : Family α → ℝ) (hm : ∀ T,0 ≤ m T) (supp : ∀ T,m T≠0 → T⊆C) :
    ordered (fun q (T : Family α) => decide (q∈T)) b is m ≤
      (mass m*(∑ q∈C,(b q-inc C f q))+
       ∑ T,m T*(∑ p∈C,if ForcedAt (irr T) p then nearFee (out C f p) else 0))*log 2+
      mass m*(perSite B n*(2*#C)+(#R:ℝ)*perRow B n) := by
  let x := fun q (T : Family α) => decide (q∈T)
  have split := PoolRankEntropySum.cover C R 2 b (fun q hq => by linarith only [bl q hq]) cover x is full m hm
  have each := sum_le_sum (s:=R) (fun k hk => FilledAdjacentCharge.row C f b ground b1 large
    (band k hk).1 (band k hk).2.1 (band k hk).2.2 hw cap next bl bh ih oh is nd full m hm supp)
  have h := split.trans each
  let fee := fun T (p : Site α) => if ForcedAt (irr T) p then nearFee (out C f p) else 0
  have pos (T : Family α) (p : Site α) (hp : p∈C) : 0≤fee T p := by
    have o : 0≤out C f p := sum_nonneg (fun q hq => hw p hp q hq)
    unfold fee nearFee; split <;> first | exact le_rfl | split <;> linarith
  have expSum : (∑ k∈R,∑ T,m T*(∑ p∈level C (k+1),fee T p))≤∑ T,m T*(∑ p∈C,fee T p) := by
    rw [sum_comm]; apply sum_le_sum; intro T _
    rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (subRank C R 1 _ (pos T)) (hm T)
  have heads := fullRank C R 2 (fun q => b q-inc C f q) cover
  have lower := cards C R 1
  have upper := cards C R 2
  have pr : 0≤perSite B n := by unfold perSite SharpAdjacentRows.constant; positivity
  have mu := mass_nonneg hm
  have logp : 0≤log (2:ℝ) := log_nonneg (by norm_num)
  change ordered x b is m≤∑ k∈R,((mass m*(∑ q∈level C (k+2),(b q-inc C f q))+
    ∑ T,m T*(∑ p∈level C (k+1),fee T p))*log 2+
    mass m*(perSite B n*((#(level C (k+1)):ℝ)+#(level C (k+2)))+perRow B n)) at h
  simp only [sum_add_distrib,← sum_mul,← mul_sum,sum_const,nsmul_eq_mul,heads] at h
  change ordered x b is m≤(mass m*(∑ q∈C,(b q-inc C f q))+
    ∑ T,m T*(∑ p∈C,fee T p))*log 2+mass m*(perSite B n*(2*#C)+(#R:ℝ)*perRow B n)
  linarith only [h,mul_le_mul_of_nonneg_right expSum logp,
    mul_le_mul_of_nonneg_left (add_le_add lower upper) (mul_nonneg mu pr)]
end AllAdjacentCharge
