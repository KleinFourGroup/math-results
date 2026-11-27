import ClosureSystems.SharpPoolDensity
import ClosureSystems.PoolEdgePrices
import ClosureSystems.BandSiteMass

/-! Equation (4) on the actual integral comparison pool. The only charges
in the conclusion are marked centers and undiscarded violations of lengths
one through three; all longer edges are already included in the K/m error. -/
open Finset ChainModel StoppedDyadCharge AcquiredPointLift ChangingWitnesses
open PaperShortSum PoolEdgePrices SharpPoolDensity
open scoped Classical
namespace IntegralPoolScore
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem bound (C : Family α) (name : Finset α → α) (marks : Finset α → Finset α)
    (hout : ∀ u ∈ C, name u ∉ u) {k w L F : ℕ} (even : Fintype.card α=2*k)
    (hm : 1024≤Fintype.card α) (sq : L^2≤Fintype.card α) (hw : 262144≤w)
    (hL : 8*w≤L) (rk : ∀ u ∈ C, k≤#u ∧ #u≤k+L)
    (near : ∀ u ∈ C, 32*#(PoolChain.badUp C (fun u => some (name u)) u) ≤ Fintype.card α)
    (far : ∀ u ∈ C, #(PoolChain.midExc C (fun u => some (name u)) u)≤F)
    (hf : 256*F≤(Fintype.card α)^2) (tail : F*L^3≤(Fintype.card α)^3) :
    (#C:ℝ) ≤ ((2*k).choose k:ℝ)*(1+(base w+2*1000000000000)/(Fintype.card α:ℝ)) +
      (1000000000000*Real.exp 8)*∑ u ∈ C, nearFee C name marks (Fintype.card α) L u := by
  let m := Fintype.card α
  let mass : ℝ := (Fintype.card α).factorial
  let K : ℝ := (2*k).choose k
  let A : ℝ := 1000000000000
  let e := nearFee C name marks m L
  have mp : (0:ℝ)<(m:ℝ) := by dsimp [m]; exact_mod_cast (show 0<Fintype.card α by omega)
  have fp : 0 < mass := by dsimp [mass]; exact_mod_cast Nat.factorial_pos _
  have kp : 0<K := by dsimp [K]; exact_mod_cast Nat.choose_pos (by omega)
  have ap : 0≤A := by norm_num [A]
  have small : 32*L≤Fintype.card α := by nlinarith [Nat.mul_le_mul_right L (show 32≤L by omega)]
  let lab := fun u => some (name u)
  have ret := NestedWitnessVariance.restart C lab even hm sq rk (fun u hu y hy => by
    have eq := Option.some.inj hy; exact eq ▸ hout u hu) near
    (fun u hu => (Nat.mul_le_mul_left 256 (far u hu)).trans hf)
  have density := SharpPoolDensity.bound C name marks hout even hm sq hw hL rk near far hf
  have sv := VarianceSourceSum.site_mass C (show k+L≤Fintype.card α by omega) (fun u hu => (rk u hu).2)
    (by norm_num : (1/2:ℝ)<1) ret
  change (∑ u ∈ C, site u) ≤ mass/(1-(1/2:ℝ)) at sv
  have sv' : (∑ u ∈ C, site u) ≤ 2*mass := by
    apply sv.trans_eq; ring
  have pe (u : Finset α) (hu : u ∈ C) : site u ≤ Real.exp 8/K*mass :=
    (div_le_iff₀ fp).mp (BandSiteMass.visit u even (by omega) (by omega : 2*L≤k)
      (even ▸ sq) (rk u hu).1 (rk u hu).2)
  have tailR : (F:ℝ)*unitFee m L 4 ≤ 1/(m:ℝ) := by
    have b : (F:ℝ)*(L:ℝ)^3 ≤ (m:ℝ)^3 := by exact_mod_cast tail
    change (F:ℝ)*((L:ℝ)^3/(m:ℝ)^4) ≤ 1/(m:ℝ)
    rw [← mul_div_assoc,div_le_div_iff₀ (pow_pos mp _) mp]
    nlinarith [mul_le_mul_of_nonneg_right b mp.le]
  have per (u : Finset α) (hu : u ∈ C) : site u*price C name marks L u ≤
      (A*(Real.exp 8/K*mass))*e u + (A/(m:ℝ))*site u := by
    have ep : 0≤e u := by unfold e nearFee unitFee; positivity
    have sp : 0 ≤ site u := by unfold site count; positivity
    have loc := PoolEdgePrices.source C name marks even hm sq (by omega : 1≤L) rk u hu (far u hu)
    change price C name marks L u ≤ A*(e u+(F:ℝ)*unitFee m L 4) at loc
    have l := mul_le_mul_of_nonneg_left (loc.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl tailR) ap)) sp
    have hi := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pe u hu) ep) ap
    calc _ ≤ _ := l
         _ = A*(site u*e u)+(A/(m:ℝ))*site u := by ring
         _ ≤ _ := add_le_add hi le_rfl
         _ = _ := by ring
  have sum := sum_le_sum per
  rw [sum_add_distrib,← mul_sum,← mul_sum] at sum
  have pay := sum.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left sv' (div_nonneg ap mp.le)))
  rw [show ((Fintype.card α).choose k:ℝ)=K by simp [K,even]] at density
  change (#C:ℝ)*mass/K ≤ mass*(1+base w/(m:ℝ)) + _ at density
  have raw := density.trans (add_le_add le_rfl pay)
  change (#C:ℝ) ≤ K*(1+(base w+2*A)/(m:ℝ)) + (A*Real.exp 8)*(∑ u ∈ C, e u)
  apply le_of_mul_le_mul_right (a := mass/K) _ (div_pos fp kp)
  calc _ = (#C:ℝ)*mass/K := by ring
       _ ≤ _ := raw
       _ = _ := by field_simp; ring

end IntegralPoolScore
