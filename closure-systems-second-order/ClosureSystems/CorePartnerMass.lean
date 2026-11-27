import ClosureSystems.CoreFlowMoment

/-! A saturated vertex meets many other lower facets when its outgoing
edges lead to columns of substantial total inflow. Tiny edges and the
return to the same vertex are charged explicitly. -/
open Finset CoreFlowMoment
open scoped Classical
namespace CorePartnerMass
variable {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq P]
variable (w : P → Q → ℝ)

noncomputable def heavy (u : ℝ) (p : P) (q : Q) := if u ≤ w p q then w p q else 0
noncomputable def partners (u : ℝ) (p : P) (q : Q) :=
  Finset.univ.filter (fun p' : P => p'≠p ∧ u ≤ w p q ∧ u ≤ w p' q)

lemma light {I : Type*} [Fintype I] (f : I → ℝ) {n : ℕ}
    (degree : #(univ.filter (fun i => 0 < f i)) ≤ n) {u : ℝ} (hu : 0 ≤ u) :
    (∑ i, (f i - if u ≤ f i then f i else 0)) ≤ n*u := by
  have each (i : I) : (f i - if u ≤ f i then f i else 0) ≤ if 0 < f i then u else 0 := by
    split_ifs <;> linarith
  apply (sum_le_sum (fun i _ => each i)).trans
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast degree) hu

theorem bound {n : ℕ} {c u : ℝ} (hu : 0 < u) (hc : 0 ≤ c)
    (hw : ∀ p q, 0 ≤ w p q) (cap : ∀ p q, w p q ≤ c)
    (col : ∀ q, incoming w q ≤ 1)
    (nd : ∀ q, #(univ.filter (fun p => 0 < w p q)) ≤ n)
    (p : P) (row : outgoing w p ≤ 1)
    (nr : #(univ.filter (fun q => 0 < w p q)) ≤ n) :
    moment w p ≤ 2*n*u+c+c^2*(∑ q, (#(partners w u p q):ℝ)) := by
  let v := heavy w u
  have vn (p : P) (q : Q) : 0 ≤ v p q := by dsimp [v,heavy]; split <;> simp [hw]
  have vw (p : P) (q : Q) : v p q ≤ w p q := by dsimp [v,heavy]; split <;> simp [hw]
  have vl (q : Q) : incoming w q - incoming v q ≤ n*u := by
    unfold incoming; rw [← sum_sub_distrib]
    exact light (fun p => w p q) (nd q) hu.le
  have rl : (∑ q, (w p q-v p q)) ≤ n*u := light (w p) nr hu.le
  have vs : (∑ q, v p q) ≤ 1 := (sum_le_sum (fun q _ => vw p q)).trans row
  have price (q : Q) : w p q*incoming w q ≤ v p q*incoming v q + (w p q-v p q) + v p q*(n*u) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr (vw p q)) (sub_nonneg.mpr (col q)),
      mul_le_mul_of_nonneg_left (vl q) (vn p q)]
  have costs := sum_le_sum (s := (univ : Finset Q)) (fun q _ => price q)
  simp only [sum_add_distrib,← sum_mul] at costs
  have nu : 0 ≤ (n:ℝ)*u := by positivity
  have loss := mul_le_mul_of_nonneg_right vs nu
  have colprice (q : Q) : v p q*incoming v q ≤ v p q*c+(#(partners w u p q):ℝ)*c^2 := by
    have each (r : P) : v p q*v r q ≤ (if r=p then v p q*c else 0) +
        (if r ∈ partners w u p q then c^2 else 0) := by
      by_cases eq : r=p
      · subst r; simp [partners]; exact mul_le_mul_of_nonneg_left ((vw p q).trans (cap p q)) (vn p q)
      by_cases first : u ≤ w p q
      · by_cases second : u ≤ w r q
        · simp [eq,partners,first,second]; rw [sq]
          exact mul_le_mul ((vw p q).trans (cap p q)) ((vw r q).trans (cap r q)) (vn r q) hc
        · simp [eq,partners,second,v,heavy]
      · simp [eq,partners,first,v,heavy]
    unfold incoming; rw [mul_sum]
    apply (sum_le_sum (fun r _ => each r)).trans_eq
    rw [sum_add_distrib]
    simp only [sum_ite_eq',mem_univ,ite_true]
    rw [← sum_filter]
    simp
  have cp := sum_le_sum (s := (univ : Finset Q)) (fun q _ => colprice q)
  rw [sum_add_distrib,← sum_mul,← sum_mul] at cp
  change (∑ q, w p q*incoming w q) ≤ _
  linarith only [costs,rl,loss,cp,mul_le_mul_of_nonneg_right vs hc]

end CorePartnerMass
