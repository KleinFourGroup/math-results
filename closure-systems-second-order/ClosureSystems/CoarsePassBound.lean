import Mathlib
/-! A lossless branching bound. A negative removes one query; each
positive also spends D units of a nonincreasing integer potential.
There are at most n possible positive names. Counts at the leaves
can have any uniform natural-log budget. -/
open Finset Real
namespace CoarsePassBound

theorem bound {σ ι : Type*} (size potential : σ → ℕ) (count : σ → ℝ)
    (valid : σ → Prop) {n D : ℕ} {a b base : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (price : 1+(n:ℝ)*exp (-(b*D)) ≤ exp a)
    (step : ∀ x, valid x → count x ≤ exp base ∨
      ∃ (y : σ) (I : Finset ι) (z : ι → σ), valid y ∧ (∀ i∈I,valid (z i)) ∧
        size y < size x ∧ (∀ i∈I,size (z i)<size x) ∧
        potential y ≤ potential x ∧ (∀ i∈I,potential (z i)+D ≤ potential x) ∧
        #I ≤ n ∧ count x ≤ count y+∑ i∈I,count (z i))
    (x : σ) (hx : valid x) : count x ≤ exp (base+a*size x+b*potential x) := by
  classical
  induction h : size x using Nat.strong_induction_on generalizing x with
  | h t ih =>
    rw [←h]
    rcases step x hx with leaf|⟨y,I,z,hy,hz,sy,sz,vy,vz,ni,split⟩
    · exact leaf.trans (exp_le_exp.mpr (by linarith only [mul_nonneg ha (Nat.cast_nonneg (size x) : (0:ℝ) ≤ _), mul_nonneg hb (Nat.cast_nonneg (potential x) : (0:ℝ) ≤ _)]))
    let E := base+a*(size x:ℝ)+b*(potential x:ℝ)-a
    have neg : count y ≤ exp E := by
      apply (ih _ (sy.trans_eq h) y hy rfl).trans; apply exp_le_exp.mpr
      have s : (size y:ℝ)+1 ≤ size x := by exact_mod_cast sy
      have v : (potential y:ℝ) ≤ potential x := by exact_mod_cast vy
      dsimp [E]; nlinarith only [mul_nonneg ha (sub_nonneg.mpr s),
        mul_nonneg hb (sub_nonneg.mpr v)]
    have pos (i) (hi : i∈I) : count (z i) ≤ exp E*exp (-(b*D)) := by
      rw [←exp_add]; apply (ih _ ((sz i hi).trans_eq h) (z i) (hz i hi) rfl).trans
      apply exp_le_exp.mpr
      have s : (size (z i):ℝ)+1 ≤ size x := by exact_mod_cast sz i hi
      have v : (potential (z i):ℝ)+D ≤ potential x := by exact_mod_cast vz i hi
      dsimp [E]; nlinarith only [mul_nonneg ha (sub_nonneg.mpr s),
        mul_nonneg hb (sub_nonneg.mpr v)]
    have sum := sum_le_sum pos
    simp only [sum_const,nsmul_eq_mul] at sum
    have num : (#I:ℝ) ≤ n := by exact_mod_cast ni
    calc
      _ ≤ exp E+(#I:ℝ)*(exp E*exp (-(b*D))) := split.trans (add_le_add neg sum)
      _ ≤ exp E*(1+(n:ℝ)*exp (-(b*D))) := by
        calc
          _ ≤ exp E+(n:ℝ)*(exp E*exp (-(b*D))) := by gcongr
          _ = _ := by ring
      _ ≤ exp E*exp a := mul_le_mul_of_nonneg_left price (exp_nonneg E)
      _ = _ := by rw [←exp_add]; congr 1; dsimp [E]; ring

theorem price {n D : ℕ} (hn : 0<n) (hd : 0<D) :
    1+(n:ℝ)*exp (-(3*log (n:ℝ)/D*D)) ≤ exp (1/(n:ℝ)^2) := by
  have nr : (0:ℝ)<n := by exact_mod_cast hn
  have dr : (D:ℝ)≠0 := by exact_mod_cast hd.ne'
  rw [div_mul_cancel₀ _ dr,exp_neg,show 3*log (n:ℝ)=(3:ℕ)*log (n:ℝ) by norm_num,
    exp_nat_mul,exp_log nr]
  have eq : (n:ℝ)*((n:ℝ)^3)⁻¹=1/(n:ℝ)^2 := by field_simp
  rw [eq]; linarith only [add_one_le_exp (1/(n:ℝ)^2)]
end CoarsePassBound
