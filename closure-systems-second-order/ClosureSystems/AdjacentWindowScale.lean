import Mathlib

/-! Finite scale conditions for the neighboring-row theorem. k is the
size of a common core of two distinct lower facets, hence the upper rank
is k+2. The window center has size l and exposes j+1 upper coordinates. -/
open Real
namespace AdjacentWindowScale
structure Design (n k : ℕ) where
  l : ℕ
  j : ℕ
  cut : ℕ
  g : ℕ
  draws : ℕ
  c : ℝ
  u : ℝ
  B : ℝ
  η : ℝ

namespace Design
variable {n k : ℕ} (d : Design n k)
noncomputable def ρ : ℝ := ((k+2:ℕ):ℝ)/((d.j+1:ℕ):ℝ)
def V : ℝ := 1+d.B
noncomputable def t : ℝ := d.ρ*log 2/(8*d.V)

def Valid : Prop :=
  2 ≤ n ∧ d.l+d.j=k+1 ∧ 1 ≤ d.cut ∧ 0 < d.g ∧ 0 < d.u ∧ 0 ≤ d.c ∧
  1 ≤ d.B ∧ ((k+2:ℕ):ℝ)*d.c ≤ d.B ∧ 0 ≤ d.η ∧ d.η ≤ 1 ∧
  2*(d.j+1)^2 ≤ k+2 ∧
  d.ρ*d.c*d.cut+d.η*d.B ≤ 1/4 ∧
  4*(n:ℝ)*log n ≤ (d.draws:ℝ)*d.g ∧
  d.V*((2*log n)/(d.g:ℝ))*(2*((d.j+1:ℕ):ℝ)) ≤ (d.ρ*d.u)*(d.η*log 2)

lemma rescale : 0 < d.ρ := by unfold ρ; positivity
lemma scaled_cap (h : ((k+2:ℕ):ℝ)*d.c ≤ d.B) : ((d.j+1:ℕ):ℝ)*(d.ρ*d.c) ≤ d.B := by
  have eq : ((d.j+1:ℕ):ℝ)*d.ρ=((k+2:ℕ):ℝ) := by unfold ρ; field_simp
  rwa [← mul_assoc,eq]
lemma ratio (h : d.l+d.j=k+1) :
    d.ρ*((k+1).choose d.l:ℝ)=((k+2).choose d.l:ℝ) := by
  have eq := Nat.choose_mul_succ_eq (k+1) d.l
  rw [show k+1+1-d.l=d.j+1 by omega] at eq
  have re : (((k+1).choose d.l:ℝ))*((k+2:ℕ):ℝ)=((k+2).choose d.l:ℝ)*((d.j+1:ℕ):ℝ) := by exact_mod_cast eq
  unfold ρ; rw [div_mul_eq_mul_div,div_eq_iff (by positivity)]
  linarith only [re]
lemma light_rate (h : 1 ≤ d.B) : d.V*d.t=d.ρ*log 2/8 := by
  have vp : 0 < d.V := by unfold V; linarith
  unfold t; field_simp

end Design
end AdjacentWindowScale
