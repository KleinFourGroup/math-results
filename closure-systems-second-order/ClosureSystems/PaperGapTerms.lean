import ClosureSystems.SingletonCredits

/-! Normalize the cut cases at one endpoint. The bad-pivot estimate is
uniform in the cutoff, so the cutoff average spends it only once. -/
open Finset ChainModel StoppedDyadCharge AcquiredPointLift ChangingWitnesses
open RawBridgeVariance PivotPool PivotCut PsiSplit CutVarianceCases BadPivotFuture
open AveragedGapLevel SingletonEvents SingletonCredits PaperVarianceBand
open scoped Classical
namespace PaperGapTerms
variable {α : Type*} [Fintype α] [DecidableEq α]

noncomputable def badMass (C : Family α) (lab : Finset α → Option α) (b H t : ℕ) (Js : Finset ℕ) :=
  ∑ τ ∈ univ.filter (fun τ : Ordering α => pre τ t ∈ C),
    if bad C b H (pre τ b) then (∑ J ∈ Js, sumVar C lab b J (pre τ b) (pre τ t))/(#Js:ℝ) else 0

lemma bad_le (C : Family α) (lab : Finset α → Option α) (b H t : ℕ) (Js : Finset ℕ)
    (ne : Js.Nonempty) (hb : b ≤ Fintype.card α) {M : ℝ}
    (pay : ∀ J ∈ Js, count (BadPivotBits.positive C lab b H J) ≤ M) :
    badMass C lab b H t Js ≤ (Fintype.card α:ℝ)*M := by
  let S := univ.filter (fun τ : Ordering α => pre τ t ∈ C ∧ bad C b H (pre τ b))
  have num : (0:ℝ)<#Js := by exact_mod_cast ne.card_pos
  unfold badMass
  rw [← sum_filter,filter_filter,← sum_div,sum_comm,div_le_iff₀ num]
  have per (J : ℕ) (h : J ∈ Js) :
      ∑ τ ∈ S, sumVar C lab b J (pre τ b) (pre τ t) ≤ (Fintype.card α:ℝ)*M :=
    (PivotAverages.bad_total C lab b H J t hb).trans (mul_le_mul_of_nonneg_left (pay J h) (by positivity))
  have bd := sum_le_sum per
  rw [sum_const,nsmul_eq_mul,mul_comm] at bd
  exact bd

noncomputable def dirty (C : Family α) (lab : Finset α → Option α) (x : Finset α → α)
    (b : ℕ) (v : Finset α) := pJ (F C lab (x v) \ clean (F C lab (x v)) v) b 0 v

lemma good_eq (C : Family α) (lab : Finset α → Option α) (x : Finset α → α) (b H t : ℕ) :
    (∑ τ ∈ univ.filter (fun τ : Ordering α => pre τ t ∈ C),
      singletonCost C lab x b H (pre τ b) (pre τ t)) =
      total C lab x b H t (hP C b) + total C lab x b H t (eP C lab b) +
        total C lab x b H t (dirty C lab x b) := by
  simp only [singletonCost,← sum_filter,filter_filter,total,dirty,← sum_add_distrib]
  apply sum_congr _ (fun _ _ => rfl)
  ext τ
  simp only [mem_filter,mem_univ,true_and]
  unfold terminal
  tauto

lemma multi_eq (C : Family α) (lab : Finset α → Option α) (b t : ℕ) :
    (∑ τ ∈ univ.filter (fun τ : Ordering α => pre τ t ∈ C), g C lab (pre τ b)) =
      WitnessVarianceTail.multiMass C lab (fun _ => True) b t := by
  simp [WitnessVarianceTail.multiMass,sum_filter]

noncomputable def terms (C : Family α) (lab : Finset α → Option α) (x : Finset α → α)
    (k w L t : ℕ) :=
  let b := pivot k w t
  WitnessVarianceTail.multiMass C lab (fun _ => True) b t +
    count (NestedWitnessVariance.acquiredAt C lab k w t) +
    total C lab x b (k+L) t (hP C b) + total C lab x b (k+L) t (dirty C lab x b) +
    6/(Fintype.card α:ℝ)^3*((Fintype.card α).factorial:ℝ)

theorem cases (C : Family α) (lab : Finset α → Option α) (name x : Finset α → α)
    (hn : ∀ u ∈ C, lab u=some (name u)) {k w L t R Fmax : ℕ}
    (Js : Finset ℕ) (ne : Js.Nonempty) (cut : ∀ J ∈ Js, 16 ≤ J)
    (heven : Fintype.card α=2*k) (hm : 1024 ≤ Fintype.card α) (hsq : L^2 ≤ Fintype.card α)
    (ranks : ∀ u ∈ C, k ≤ #u ∧ #u ≤ k+L) (hF : ∀ u ∈ C, #(PoolChain.midExc C lab u) ≤ Fmax)
    (hf : Fmax ≤ (Fintype.card α)^2) (ret : Returns C 0 (k+L) (1/2))
    (hb : pivot k w t < k+L) (bt : pivot k w t ≤ t) (ht : t ≤ Fintype.card α)
    {K : ℝ} (K0 : 0≤K) (K1 : K≤13) (rho : ((R+#Js:ℝ)/#Js)≤5/2) :
    let b := pivot k w t
    (∑ τ ∈ univ.filter (fun τ : Ordering α => pre τ t ∈ C),
      ((K+1)*g C lab (pre τ b) + K*((R+#Js:ℝ)/#Js+1)*singletonCost C lab x b (k+L) (pre τ b) (pre τ t) +
      K*(if bad C b (k+L) (pre τ b) then (∑ J ∈ Js, sumVar C lab b J (pre τ b) (pre τ t))/(#Js:ℝ) else 0))) ≤
      46*terms C lab x k w L t := by
  let b := pivot k w t
  let mass := ((Fintype.card α).factorial:ℝ)
  have mp : (0:ℝ)<(Fintype.card α:ℝ) := by exact_mod_cast (show 0<Fintype.card α by omega)
  have fpos : 0 < mass := by unfold mass; exact_mod_cast Nat.factorial_pos (Fintype.card α)
  have badbd := bad_le C lab b (k+L) t Js ne (bt.trans ht) (M := 6/(Fintype.card α:ℝ)^4*mass)
    (fun J h => (div_le_iff₀ fpos).mp (BadPivotBits.band C lab name hn heven hm hsq ranks
      (by unfold b pivot; omega) hb (cut J h) hF hf ret))
  have badPrice : badMass C lab b (k+L) t Js ≤ 6/(Fintype.card α:ℝ)^3*mass := by
    apply badbd.trans_eq; field_simp
  have acq := acquired C lab name x hn (H := k+L) ht bt
  have sum0 (f : Finset α → ℝ) (hf : ∀ v, 0≤f v) : 0≤total C lab x b (k+L) t f :=
    sum_nonneg (fun τ _ => hf (pre τ b))
  have hg : 0≤WitnessVarianceTail.multiMass C lab (fun _ => True) b t := by
    rw [← multi_eq]; exact sum_nonneg (fun _ _ => g_nonneg ..)
  have h0 := sum0 (hP C b) (fun _ => by unfold hP; positivity)
  have e0 := sum0 (eP C lab b) (fun _ => by unfold eP; positivity)
  have d0 := sum0 (dirty C lab x b) (fun _ => pJ_nonneg ..)
  have price0 : 0≤6/(Fintype.card α:ℝ)^3*mass := by positivity
  have κ : K*((R+#Js:ℝ)/#Js+1) ≤ 46 := by
    nlinarith [mul_le_mul_of_nonneg_left rho K0]
  dsimp only
  simp only [sum_add_distrib,← mul_sum,good_eq,multi_eq]
  change (K+1)*_ + K*((R+#Js:ℝ)/#Js+1)*_ + K*badMass C lab b (k+L) t Js ≤ _
  unfold terms
  change _ ≤ 46*(WitnessVarianceTail.multiMass C lab (fun _ => True) b t +
    count (NestedWitnessVariance.acquiredAt C lab k w t) + total C lab x b (k+L) t (hP C b) +
    total C lab x b (k+L) t (dirty C lab x b) + 6/(Fintype.card α:ℝ)^3*mass)
  change total C lab x b (k+L) t (eP C lab b) ≤ _ at acq
  nlinarith [mul_le_mul_of_nonneg_right (show K+1≤46 by linarith) hg,
    mul_le_mul_of_nonneg_right κ (add_nonneg (add_nonneg h0 e0) d0),
    mul_le_mul_of_nonneg_left badPrice K0,mul_le_mul_of_nonneg_right (show K≤46 by linarith) price0]

end PaperGapTerms
