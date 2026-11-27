import ClosureSystems.LeafMatchingCount

/-! Matching counts for actual leaf sets. The two cardinal budgets and
growth factor are explicit in the hypergraph parameters. -/
open Finset LinearLeafPivot LeafMatchingCount Real
open scoped Classical
namespace LeafMatchingActual
variable {E V : Type*} [DecidableEq E] [DecidableEq V] [Fintype V]
variable (L : E → Finset V)

omit [Fintype V] in
lemma removed (S : Finset E) (e : E) :
    #(residual L S e) + #(neighbors L S e) ≤ #S := by
  have dj : Disjoint (residual L S e) (neighbors L S e) := by
    rw [Finset.disjoint_left]; intro f hr hb
    exact (mem_filter.mp hb).2.2 (mem_filter.mp hr).2
  rw [← card_union_of_disjoint dj]
  apply card_le_card (union_subset _ _)
  · exact (filter_subset ..).trans (erase_subset ..)
  · exact filter_subset ..

lemma incidence (S : Finset E) {a d : ℕ} (sizes : ∀ e ∈ S, a≤#(L e))
    (degrees : ∀ v : V, deg L S v≤d) : a*#S≤Fintype.card V*d := by
  have q := sum_le_sum sizes
  have h := sum_le_sum (s := (univ : Finset V)) (fun v _ => degrees v)
  rw [total] at h
  simpa [mul_comm] using q.trans h

theorem finite (U : Finset E) {a R j : ℕ} (vpos : 0<Fintype.card V)
    (sizes : ∀ e ∈ U, a≤#(L e)) (lin : ∀ e ∈ U, ∀ f ∈ U, e≠f → #(L e ∩ L f)≤1)
    (Rbound : 2*Fintype.card V≤a*R)
    (budget : (#U:ℝ)≤R*(1+(a:ℝ)^2/(2*Fintype.card V))^j) :
    #(matchings L U) ≤ 2^R*initialSum #U j := by
  apply bound L U R _ (by positivity) _ U (Subset.refl _) j budget
  intro S su big
  have sx : S.Nonempty := card_pos.mp (by omega)
  obtain ⟨e,he,high⟩ := exists_pivot L S sx (fun e he => sizes e (su he))
    (fun e he f hf => lin e (su he) f (su hf)) (Rbound.trans (Nat.mul_le_mul_left _ big.le))
  refine ⟨e,he,?_⟩
  let x : ℝ := #S
  let y : ℝ := #(residual L S e)
  let z : ℝ := #(neighbors L S e)
  let v : ℝ := Fintype.card V
  have rem : y+z≤x := by dsimp [x,y,z]; exact_mod_cast removed L S e
  have hz : 0≤z := by dsimp [z]; positivity
  have hy : y≤x := by linarith
  have hi : (a:ℝ)^2*x≤2*v*z := by dsimp [x,v,z]; exact_mod_cast high
  have pos : 0<2*v := by dsimp [v]; positivity
  have pay : (a:ℝ)^2/(2*v)*y≤z := by
    rw [div_mul_eq_mul_div,div_le_iff₀ pos]
    exact (mul_le_mul_of_nonneg_left hy (by positivity)).trans (by linarith only [hi])
  change (1+(a:ℝ)^2/(2*v))*y≤x
  linarith only [pay,rem]

theorem small (U : Finset E) {a R : ℕ} (sizes : ∀ e ∈ U, a≤#(L e))
    (lin : ∀ e ∈ U, ∀ f ∈ U, e≠f → #(L e ∩ L f)≤1)
    (Rbound : 2*Fintype.card V≤a*R) (wide : 2*Fintype.card V<a^2) :
    #(matchings L U) ≤ 2^R := by
  have h : #U≤R := by
    by_contra! big
    have un := card_pos.mp (by omega : 0<#U)
    obtain ⟨e,_,hi⟩ := exists_pivot L U un sizes lin (Rbound.trans (Nat.mul_le_mul_left _ big.le))
    have less := Nat.mul_lt_mul_of_pos_right wide (by omega : 0<#U)
    exact (not_lt_of_ge hi) (lt_of_le_of_lt (Nat.mul_le_mul_left _ (card_filter_le ..)) less)
  exact (card_filter_le ..).trans ((card_powerset _).le.trans (Nat.pow_le_pow_right (by decide) h))

end LeafMatchingActual
