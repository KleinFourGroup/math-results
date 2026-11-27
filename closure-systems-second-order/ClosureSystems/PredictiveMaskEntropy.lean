import ClosureSystems.SplitEntropy

/-! Source coding with a public predictor. A finite sample word and a
Bernoulli correction code describe a target mask under any nonnegative law.
The sample word may contain bits outside the set being predicted. -/
open Finset Real SplitEntropy
open scoped Classical
namespace PredictiveMaskEntropy
variable {G B I : Type*} [Fintype G] [Fintype B] [Nonempty B] [Fintype I]

noncomputable def law {X : Type*} [Fintype X] (f : I → X) (w : I → ℝ) (x : X) :=
  ∑ i, if f i=x then w i else 0

lemma push {X : Type*} [Fintype X] (f : I → X) (w : I → ℝ) (v : X → ℝ) :
    (∑ x, law f w x*v x) = ∑ i, w i*v (f i) := by
  simp only [law,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]; simp

noncomputable def likelihood (p : ℝ) (guess mask : G → Bool) :=
  ∏ v, if mask v=guess v then 1-p else p

lemma positive {p : ℝ} (hp : 0<p) (hp1 : p<1) (guess mask : G → Bool) :
    0 < likelihood p guess mask := prod_pos (fun v _ => by split <;> linarith)

lemma normalized {p : ℝ} (guess : G → Bool) : ∑ mask, likelihood p guess mask=1 := by
  unfold likelihood
  rw [← Fintype.prod_sum (fun v bit => if bit=guess v then 1-p else p)]
  apply prod_eq_one
  intro v _
  cases guess v <;> simp

noncomputable def mistakes (guess mask : G → Bool) : ℝ :=
  ∑ v, if mask v=guess v then 0 else 1

theorem charge (w : I → ℝ) (hw : ∀ i, 0≤w i) (key : I → B) (mask : I → G → Bool)
    (guess : B → G → Bool) {p : ℝ} (hp : 0<p) (hp1 : p<1) :
    potential (law mask w) ≤
      mass w*(log (Fintype.card B)-(Fintype.card G:ℝ)*log (1-p)) -
      log p*(∑ i, w i*mistakes (guess (key i)) (mask i)) := by
  let N : ℝ := Fintype.card B
  have np : 0<N := by dsimp [N]; exact_mod_cast Fintype.card_pos
  let ref := fun a : G → Bool => (∑ b : B, likelihood p (guess b) a)/N
  have pos (a : G → Bool) : 0<ref a := by
    unfold ref
    exact div_pos (sum_pos (fun b _ => positive hp hp1 _ _) univ_nonempty) np
  have one : ∑ a, ref a=1 := by
    simp only [ref,← sum_div]
    rw [sum_comm]
    simp [normalized,N,np.ne']
  have logbd (i : I) :
      -log (ref (mask i)) ≤ log N - (Fintype.card G:ℝ)*log (1-p) - log p*mistakes (guess (key i)) (mask i) := by
    have lower : likelihood p (guess (key i)) (mask i)/N ≤ ref (mask i) :=
      div_le_div_of_nonneg_right (single_le_sum (fun b (_ : b∈(univ : Finset B)) => (positive hp hp1 _ _).le)
        (mem_univ (key i))) np.le
    have l := log_le_log (div_pos (positive hp hp1 _ _) np) lower
    rw [log_div (positive hp hp1 _ _).ne' np.ne'] at l
    have le0 : log (1-p)≤0 := log_nonpos (by linarith) (by linarith)
    have part (v : G) : log (1-p) + log p*(if mask i v=guess (key i) v then 0 else 1) ≤
        log (if mask i v=guess (key i) v then 1-p else p) := by split <;> simp_all
    have sum := sum_le_sum (s := univ) (fun v _ => part v)
    simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum] at sum
    have lf : log (likelihood p (guess (key i)) (mask i)) =
        ∑ v, log (if mask i v=guess (key i) v then 1-p else p) :=
      log_prod (fun v _ => by split <;> linarith)
    unfold mistakes
    linarith only [l,lf,sum]
  have h := potential_le_cross (x := law mask w) (p := ref)
    (fun a => sum_nonneg (fun i _ => by split <;> simp_all)) pos one.le
  rw [push] at h
  have total := sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left (logbd i) (hw i))
  simp only [mul_neg,sum_neg_distrib,mul_sub,sum_sub_distrib,← sum_mul] at total
  have reorder (i : I) : w i*(log p*mistakes (guess (key i)) (mask i)) =
      log p*(w i*mistakes (guess (key i)) (mask i)) := by ring
  simp_rw [reorder] at total
  rw [← mul_sum] at total
  apply h.trans
  unfold mass
  dsimp only [N] at total
  linarith only [total]

end PredictiveMaskEntropy
