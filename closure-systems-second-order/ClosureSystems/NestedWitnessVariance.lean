import ClosureSystems.PaperVarianceBand
import ClosureSystems.VarianceBandConstants

/-! # The nested witness estimate on the square-root block

This is the acquired-label and full-multiplicity inequality of the sharp
counting proof, summed over the paper's actual dyads on one uniform ordering.
The pool can change its outstanding labels at every pivot. The conclusion is
uniform in the number of dyads, the pool and its labeling.
-/
open Finset ChainModel StoppedDyadCharge ChangingWitnesses WitnessVarianceTail
open VarianceSourceSum PaperVarianceBand
open scoped Classical Nat
namespace NestedWitnessVariance
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem finite (C : Family α) (lab : Finset α → Option α) (name : Finset α → α)
    (hname : ∀ u ∈ C, lab u = some (name u) ∧ name u ∉ u) (B : Band α)
    (ranks : ∀ u ∈ C, #u ≤ B.H) (room : B.H + B.q ≤ Fintype.card α)
    (scale : ∀ u ∈ C, ∀ t ∈ B.ts, #u < B.b t → B.b t - #u ≤ 2*B.z t)
    {r : ℝ} (hr : r ≤ 1/2) (ret : Returns C 0 B.H r)
    {F : ℕ} (hF : ∀ p ∈ C, #(PoolChain.midExc C lab p) ≤ F)
    (hm : 1 ≤ Fintype.card α) (hq : Fintype.card α ≤ 8*B.q)
    (hl : B.L^2 ≤ Fintype.card α) (hf : F ≤ (Fintype.card α)^2)
    (hd : (Fintype.card α)^6 ≤ (Fintype.card α-B.H).choose 16) :
    (∑ t ∈ B.ts, (Fintype.card α : ℝ)/(B.z t : ℝ)^2 *
        (count (Acquired C lab B t) + multiMass C lab (fun _ => True) (B.b t) t)) /
      ((Fintype.card α)! : ℝ) ≤ 135000/(Fintype.card α:ℝ) := by
  have hr1 : r < 1 := by linarith
  have s := source_sum C lab name hname B ranks room scale hr1 ret hF
  have u := multi C lab B (fun _ => True) (fun _ _ _ _ _ => Iff.rfl) hr1
    (fun _ _ p hp _ hi => ret p hp (Nat.zero_le _) hi) hF
  have allMass : count (fun _ : Ordering α => True) = ((Fintype.card α)! : ℝ) := by
    simp [count]
  rw [allMass] at u
  have bound := VarianceBandConstants.normalized (m := (Fintype.card α:ℝ)) (q := (B.q:ℝ))
    (L := (B.L:ℝ)) (F := (F:ℝ)) (D := ((Fintype.card α-B.H).choose 16:ℝ))
    (s := 1-r) (by exact_mod_cast hm) (by exact_mod_cast hq) (by exact_mod_cast hl)
    (by exact_mod_cast hf) (by exact_mod_cast hd) (by linarith)
  have hp : 1/(1-r) * (2/(B.q:ℝ)) * priceBound B r F 1 0 +
      3*priceBound B r F 2 0 + (Fintype.card α:ℝ)*priceBound B r F 2 2 ≤
        135000/(Fintype.card α:ℝ) := by
    norm_num [priceBound] at bound ⊢
    exact bound
  have hfact : (0:ℝ) < ((Fintype.card α)! : ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [div_le_iff₀ hfact]
  simp only [mul_add, sum_add_distrib]
  refine (add_le_add s u).trans ?_
  calc
    _ = (1/(1-r) * (2/(B.q:ℝ)) * priceBound B r F 1 0 +
         3*priceBound B r F 2 0 + (Fintype.card α:ℝ)*priceBound B r F 2 2) * ((Fintype.card α)! : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hp hfact.le

def acquiredAt (C : Family α) (lab : Finset α → Option α) (k w t : ℕ) (τ : Ordering α) : Prop :=
  pre τ t ∈ C ∧ 1 ≤ #(PivotPool.W C lab (pre τ (pivot k w t))) ∧
    ∃ a ≤ pivot k w t, pre τ a ∈ C ∧ ∃ x, lab (pre τ a) = some x ∧ x ∈ pre τ (pivot k w t)

theorem paper (C : Family α) (lab : Finset α → Option α) (name : Finset α → α)
    (hname : ∀ u ∈ C, lab u = some (name u) ∧ name u ∉ u) {k w L F : ℕ}
    (heven : Fintype.card α = 2*k) (hm : 1024 ≤ Fintype.card α)
    (hw : 4 ≤ w) (hL : 8*w ≤ L) (hsq : L^2 ≤ Fintype.card α)
    (ranks : ∀ u ∈ C, k ≤ #u ∧ #u ≤ k+L) (ret : Returns C 0 (k+L) (1/2))
    (hF : ∀ p ∈ C, #(PoolChain.midExc C lab p) ≤ F) (hf : F ≤ (Fintype.card α)^2) :
    (∑ t ∈ Icc (k+8*w) (k+L), (Fintype.card α : ℝ)/(scale k w t : ℝ)^2 *
      (count (acquiredAt C lab k w t) + multiMass C lab (fun _ => True) (pivot k w t) t)) /
      ((Fintype.card α)! : ℝ) ≤ 135000/(Fintype.card α:ℝ) := by
  let m := Fintype.card α
  have small : 8*L ≤ m := by nlinarith [Nat.mul_le_mul_right L (show 8 ≤ L by omega)]
  let q := m/4
  have hq : 0 < q := by dsimp [q,m]; omega
  have hroom : k+L+16 ≤ Fintype.card α := by dsimp [m] at small; omega
  have hden : k+L+4+q ≤ Fintype.card α := by dsimp [q,m]; dsimp [m] at small; omega
  have hhalf : k+2*L ≤ Fintype.card α := by dsimp [m] at small; omega
  let B := band (α := α) k w L q hw hL hq hroom hden hhalf
  apply finite C lab name hname B (fun u hu => (ranks u hu).2) (by change k+L+q ≤ _; omega) _ le_rfl ret hF
    (by omega) (by change m ≤ 8*(m/4); dsimp [m]; omega) hsq hf
    (VarianceBandConstants.tail hm (by change m ≤ 8*(m-(k+L)+1-16); dsimp [m] at *; omega))
  intro u hu t _ _
  change pivot k w t - #u ≤ 2*scale k w t
  dsimp [pivot]
  have := (ranks u hu).1
  omega

/-- The return hypothesis used above follows from the incident degrees of the
actual comparison pool. This permits far lists growing as m log m. -/
theorem restart (C : Family α) (lab : Finset α → Option α) {k L : ℕ}
    (heven : Fintype.card α = 2*k) (hm : 1024 ≤ Fintype.card α) (hsq : L^2 ≤ Fintype.card α)
    (ranks : ∀ u ∈ C, k ≤ #u ∧ #u ≤ k+L) (outside : ∀ u ∈ C, ∀ x, lab u=some x → x ∉ u)
    (bad : ∀ u ∈ C, 32*#(PoolChain.badUp C lab u) ≤ Fintype.card α)
    (far : ∀ u ∈ C, 256*#(PoolChain.midExc C lab u) ≤ (Fintype.card α)^2) :
    Returns C 0 (k+L) (1/2) := by
  intro u hu _ hH
  by_cases halt : #u = k+L
  · simp [count, halt]
  have hs : 32*L ≤ Fintype.card α := by
    by_cases h : 32 ≤ L
    · nlinarith [Nat.mul_le_mul_right L h]
    · omega
  have rk := ranks u hu
  let d := Fintype.card α-#u
  have large : Fintype.card α ≤ 4*d := by dsimp [d]; omega
  have larges : Fintype.card α ≤ 8*(d-1) := by omega
  have choose : (Fintype.card α)^2 ≤ 64*d.choose 2 := by
    have eq := Nat.descFactorial_eq_factorial_mul_choose d 2
    simp [Nat.descFactorial_succ, Nat.factorial] at eq
    nlinarith [Nat.mul_le_mul large larges]
  have num := PoolChain.restart_prob C lab (u := u) (H := k+L) rfl (outside u hu)
    (by omega) (by omega) (by omega) (by omega)
  apply num.trans
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  have db : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have dc : 0 < (d.choose 2:ℝ) := by exact_mod_cast Nat.choose_pos (by omega : 2 ≤ d)
  have b := bad u hu
  have f := far u hu
  have e1 : ((k+L-#u:ℕ):ℝ)/(d:ℝ) ≤ 1/8 := by rw [div_le_div_iff₀ db (by norm_num)]; exact_mod_cast (show (k+L-#u)*8 ≤ 1*d by omega)
  have e2 : (#(PoolChain.badUp C lab u):ℝ)/(d:ℝ) ≤ 1/8 := by rw [div_le_div_iff₀ db (by norm_num)]; exact_mod_cast (show #(PoolChain.badUp C lab u)*8 ≤ 1*d by omega)
  have e3 : (#(PoolChain.midExc C lab u):ℝ)/(d.choose 2:ℝ) ≤ 1/4 := by rw [div_le_div_iff₀ dc (by norm_num)]; exact_mod_cast (show #(PoolChain.midExc C lab u)*4 ≤ 1*d.choose 2 by omega)
  change _ / (d:ℝ) + _ / (d:ℝ) + _ / (d.choose 2:ℝ) ≤ _
  linarith

end NestedWitnessVariance
