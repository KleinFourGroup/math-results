import ClosureSystems.DistinctSampleMean

/-! A lower tail for a uniform subset of distinct facets. The error is
twice exp(-s delta^2/4), uniformly for arbitrary weights in [0,1]. -/
open Finset Real DistinctSampleMGF DistinctSampleMean
open scoped Classical
namespace FacetSampleTail
variable {V : Type*} [DecidableEq V]

lemma chord {t x : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    exp (-t*x) ≤ 1+(-t+t^2)*x := by
  have e : exp (-t) ≤ 1-t+t^2 := by
    rw [exp_neg,inv_eq_one_div,div_le_iff₀ (exp_pos _)]
    have pos : 0 ≤ 1-t+t^2 := by nlinarith [sq_nonneg (t-1/2)]
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp t) pos
    nlinarith [pow_nonneg ht 3]
  have c := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (-t)) (sub_nonneg.mpr hx1) hx
    (show (1-x)+x=1 by ring)
  simp only [smul_eq_mul,mul_zero,zero_add,exp_zero,mul_one] at c
  rw [mul_comm (-t) x]
  apply c.trans
  nlinarith [mul_le_mul_of_nonneg_left e hx]

theorem below (S : Finset V) (x : V → ℝ) (hx : ∀ v, 0 ≤ x v) (hx1 : ∀ v, x v ≤ 1)
    {s : ℕ} (hp : 0 < #S) (small : 2*s^2 ≤ #S) {μ δ : ℝ}
    (mean : (∑ v ∈ S, x v)=(#S:ℝ)*μ) (m1 : μ ≤ 1) (d0 : 0 ≤ δ) :
    (#((S.powersetCard s).filter (fun T => ∑ v ∈ T, x v ≤ (s:ℝ)*(μ-δ))):ℝ) ≤
        2*((#S).choose s:ℝ)*exp (-(s:ℝ)*δ^2/4) := by
  let t := δ/2
  let w := fun v => exp (-t*x v)
  have t0 : 0 ≤ t := by dsimp [t]; positivity
  have summed := sum_le_sum (s := S) (fun v _ => chord t0 (hx v) (hx1 v))
  rw [sum_add_distrib,← mul_sum,mean,sum_const,nsmul_eq_mul,mul_one] at summed
  have avg : (∑ v ∈ S, w v) ≤ (#S:ℝ)*exp ((-t+t^2)*μ) := by
    apply summed.trans
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp ((-t+t^2)*μ)) (Nat.cast_nonneg #S)
    linarith only [h]
  have mg := product_bound S w (fun _ => (exp_pos _).le) hp small (exp_pos _).le avg
  let bad := (S.powersetCard s).filter (fun T => ∑ v ∈ T, x v ≤ (s:ℝ)*(μ-δ))
  let b := exp (-t*((s:ℝ)*(μ-δ)))
  have weight (T : Finset V) (hT : T∈bad) : b ≤ ∏ v ∈ T, w v := by
    dsimp [b,w]; rw [← exp_sum,← mul_sum]; apply exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left (mem_filter.mp hT).2 (neg_nonpos.mpr t0)
  have hit := sum_le_sum weight
  rw [sum_const,nsmul_eq_mul] at hit
  have incl : bad ⊆ S.powersetCard s := filter_subset .. 
  have total := hit.trans (sum_le_sum_of_subset_of_nonneg incl (fun T _ _ => prod_nonneg (fun _ _ => (exp_pos _).le)))
  have compare := total.trans mg
  have bp : 0 < b := exp_pos _
  apply le_of_mul_le_mul_right _ bp
  apply compare.trans
  rw [← exp_nat_mul]
  dsimp [b]; rw [mul_assoc (2*_) (exp _) (exp _),← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.mpr
  dsimp [t]
  nlinarith [mul_nonneg (mul_nonneg (by positivity : 0≤(s:ℝ)) (sq_nonneg δ)) (sub_nonneg.mpr m1)]

end FacetSampleTail
