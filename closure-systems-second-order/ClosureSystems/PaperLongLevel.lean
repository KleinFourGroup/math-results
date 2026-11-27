import ClosureSystems.PaperGapTerms
import ClosureSystems.PaperDyadSum

/-! Count the genuine long-gap endpoints in the paper's cover. Both
the deterministic rank allowance and all four pivot cases use the same pool. -/
open Finset ChainModel StoppedDyadCharge AcquiredPointLift ChangingWitnesses
open PivotPool PropVDyadic PaperVarianceBand PaperDyadSum
open scoped Classical
namespace PaperLongLevel
variable {α : Type*} [Fintype α] [DecidableEq α]

noncomputable def live (C : Family α) (t : ℕ) := count (fun τ => pre τ t ∈ C)
noncomputable def lost (C : Family α) (name : Finset α → α) (k w t : ℕ) :=
  count (fun τ => pre τ t ∈ C ∧ SoftEndpointBridge.missed C name k (k+scale k w t/8) t (pre τ))
noncomputable def rankFee (m k t : ℕ) (ε : ℝ) := 2*(8*(((t-k:ℕ):ℝ)/k) + ε*(((t-k:ℕ):ℝ)^2/m))

theorem level (C : Family α) (lab : Finset α → Option α) (name x : Finset α → α)
    (hn : ∀ u ∈ C, lab u=some (name u) ∧ name u ∉ u)
    (hx : ∀ v, #(W C lab v)=1 → W C lab v={x v}) {k w L F i t : ℕ}
    (even : Fintype.card α=2*k) (hm : 1024≤Fintype.card α) (hsq : L^2≤Fintype.card α)
    (hw : 16≤w) (hL : 8*w≤L) (ranks : ∀ u ∈ C, k≤#u ∧ #u≤k+L)
    (hF : ∀ u ∈ C, #(PoolChain.midExc C lab u)≤F) (hf : F≤(Fintype.card α)^2)
    (ret : Returns C 0 (k+L) (1/2)) {ε : ℝ} (he : 0<ε)
    (hi : i ∈ Dy k (k+L) w) (ht : t ∈ row k w L i) :
    count (fun τ => pre τ t ∈ C ∧ ∃ a ∈ Icc k (A₀ k w i), pre τ a ∈ C) ≤
      rankFee (Fintype.card α) k t ε * live C t + lost C name k w t +
      (1472/ε)*((Fintype.card α:ℝ)/(scale k w t:ℝ)^2)*PaperGapTerms.terms C lab x k w L t := by
  have w1 : 1≤w := by omega
  have small : 32*L≤Fintype.card α := by nlinarith [Nat.mul_le_mul_right L (show 32≤L by omega)]
  obtain ⟨blo,_,top,sep,spos,ra,half,_,_,js,ne,mu⟩ :=
    dyad_ok (lo := k) (H := k+L) (m := Fintype.card α) (G := 0) (Ex := 0) w1
      (by omega) (by omega) (by omega) (by omega) hi
  obtain ⟨low,high⟩ := mem_Icc.mp ht
  obtain ⟨ez,eb,ea⟩ := in_row w1 ht
  have bk : k ≤ Bk k w i := by unfold Bk; omega
  have sm : w≤Sk w i := by unfold Sk; simpa using Nat.mul_le_mul_right w (Nat.one_le_two_pow (n := i))
  let K := (((t-Bk k w i-1+Sk w i:ℕ):ℝ)/(Sk w i:ℝ))
  have K1 : K≤13 := by
    apply le_trans _ (K_le (lo := k) (H := k+L) (k := i) w1)
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast (show t-Bk k w i-1+Sk w i≤T₂ k (k+L) w i-Bk k w i-1+Sk w i by omega)
  have cases := PaperGapTerms.cases C lab name x (fun u hu => (hn u hu).1)
    (k := k) (w := w) (L := L) (t := t) (R := Rk w i) (Jk w i) ne
    (fun J h => by have := (mem_Icc.mp (js h)).1; omega) even hm hsq ranks hF hf ret
    (by rw [eb]; omega) (by rw [eb]; omega) (by omega) (K := K) (by dsimp [K]; positivity) K1 (rho_le w i)
  dsimp only at cases
  rw [eb] at cases
  have base := AveragedGapLevel.level C lab name x hn hx (lo := k) (b := Bk k w i)
    (H := k+L) (t := t) (by omega) (by omega) (by omega) spos ra (by omega)
    (Jk w i) js ne mu he
  dsimp only at base
  have htR : (0:ℝ)<t := by exact_mod_cast (show 0<t by omega)
  have hkR : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have hmR : (0:ℝ)<(Fintype.card α:ℝ) := by exact_mod_cast (show 0<Fintype.card α by omega)
  have gap : (8*Sk w i)≤t-k := by change k+8*Sk w i ≤ t at low; omega
  have zpos : (0:ℝ)<(scale k w t:ℝ) := by rw [ez]; positivity
  have re : 2*(8*(((t-Bk k w i:ℕ):ℝ)/(t:ℝ))+ε*Mu (Fintype.card α) w i) ≤
      rankFee (Fintype.card α) k t ε := by
    have fr : ((t-Bk k w i:ℕ):ℝ)/t ≤ ((t-k:ℕ):ℝ)/k := div_le_div₀ (by positivity)
      (by exact_mod_cast (show t-Bk k w i≤t-k by omega)) hkR (by exact_mod_cast (show k≤t by omega))
    have sz : (((8*Sk w i:ℕ):ℝ))^2 ≤ ((t-k:ℕ):ℝ)^2 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast gap) _
    have ar := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right sz hmR.le) he.le
    unfold rankFee Mu
    unfold Sk at ar
    exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left fr (by norm_num)) ar) (by norm_num)
  have fee : 2*(16/(ε*Mu (Fintype.card α) w i))*46 =
      (1472/ε)*((Fintype.card α:ℝ)/(scale k w t:ℝ)^2) := by
    change 2*(16/(ε*(((8*Sk w i:ℕ):ℝ)^2/(Fintype.card α:ℝ))))*46=_
    rw [← ez]; field_simp; ring
  unfold lost live
  rw [ea,← fee,mul_assoc]
  apply base.trans
  apply add_le_add (add_le_add (mul_le_mul_of_nonneg_right re (by unfold count; positivity)) le_rfl)
  apply mul_le_mul_of_nonneg_left cases (by positivity)

end PaperLongLevel
