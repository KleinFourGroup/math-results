import ClosureSystems.PoolRankAllowance
import ClosureSystems.SharpPoolGaps

/-! The sharp gap theorem bounds the cardinality of the actual pool after
all empty-chain and rank-deficit allowances have been spent. -/
open Finset ChainModel StoppedDyadCharge AcquiredPointLift ChangingWitnesses
open PivotPool PropVDyadic PaperLongLevel PaperShortSum PoolDensityIdentity PaperGapBudget
open scoped Classical
namespace SharpPoolDensity
variable {α : Type*} [Fintype α] [DecidableEq α]

noncomputable def base (w : ℕ) : ℝ := 2*(32*w+18432)+2+23552*135006
noncomputable def price (C : Family α) (name : Finset α → α) (marks : Finset α → Finset α)
    (L : ℕ) (u : Finset α) := shortPrice C name marks u + 23552*cleanPrice C name marks L u

theorem bound (C : Family α) (name : Finset α → α) (marks : Finset α → Finset α)
    (hout : ∀ u ∈ C, name u ∉ u) {k w L F : ℕ} (even : Fintype.card α=2*k)
    (hm : 1024≤Fintype.card α) (sq : L^2≤Fintype.card α) (hw : 262144≤w)
    (hL : 8*w≤L) (rk : ∀ u ∈ C, k≤#u ∧ #u≤k+L)
    (near : ∀ u ∈ C, 32*#(PoolChain.badUp C (fun u => some (name u)) u) ≤ Fintype.card α)
    (far : ∀ u ∈ C, #(PoolChain.midExc C (fun u => some (name u)) u)≤F)
    (hf : 256*F≤(Fintype.card α)^2) :
    (#C:ℝ)*((Fintype.card α).factorial:ℝ)/((Fintype.card α).choose k:ℝ) ≤
      ((Fintype.card α).factorial:ℝ)*(1+base w/(Fintype.card α:ℝ)) +
      ∑ u ∈ C, site u*price C name marks L u := by
  let m := Fintype.card α
  let lab := fun u => some (name u)
  have nh : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  let x : Finset α → α := fun v => if h : #(W C lab v)=1 then (card_eq_one.mp h).choose else Classical.choice nh
  have hx (v : Finset α) (h : #(W C lab v)=1) : W C lab v={x v} := by
    simp only [x,dite_eq_left h]; exact (card_eq_one.mp h).choose_spec
  have ret := NestedWitnessVariance.restart C lab even hm sq rk (fun u hu y hy => by
    have eq := Option.some.inj hy; exact eq ▸ hout u hu) near
    (fun u hu => (Nat.mul_le_mul_left 256 (far u hu)).trans hf)
  have g := SharpPoolGaps.bound C name x marks hout hx even hm sq (show 16≤w by omega)
    hL rk near far hf (by norm_num : (0:ℝ)<1/16)
  have det := PoolRankAllowance.allowance (w := w) C even hm sq rk ret
  have small : 32*L≤Fintype.card α := by nlinarith [Nat.mul_le_mul_right L (show 32≤L by omega)]
  have id := PoolDensityIdentity.identity C (show k+L≤Fintype.card α by omega) rk
  have d0 : 0≤deficit C k (k+L) := by
    apply sum_nonneg; intro t ht
    have le := Nat.choose_le_middle (n := Fintype.card α) (r := t)
    rw [even,Nat.mul_div_right _ (by decide : 0<2)] at le
    have cp : (0:ℝ)<((Fintype.card α).choose k:ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
    apply mul_nonneg (by unfold live count; positivity) (sub_nonneg.mpr ((div_le_one cp).mpr _))
    rw [even]; exact_mod_cast le
  have p0 : 0≤empty C (k+L) := by unfold empty count; positivity
  have wpos : (0:ℝ)<(w:ℝ) := by exact_mod_cast (show 0<w by omega)
  have enough : (23552:ℝ)*(8/(w:ℝ)) ≤ 1 := by
    rw [← mul_div_assoc,div_le_one wpos]
    exact_mod_cast (show 23552*8≤w by omega)
  have emptyPaid := mul_le_mul_of_nonneg_right enough p0
  have mp : (1:ℝ)≤(m:ℝ) := by exact_mod_cast (show 1 ≤ m by dsimp [m]; omega)
  have minor : 2/(m:ℝ)^4 ≤ 2/(m:ℝ) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by linarith)
    simpa only [pow_one] using pow_le_pow_right₀ mp (show 1≤4 by decide)
  let mass : ℝ := ((Fintype.card α).factorial:ℝ)
  have bad := mul_le_mul_of_nonneg_right minor (show 0 ≤ mass by unfold mass; positivity)
  have num : (1472:ℝ)/(1/16)=23552 := by norm_num
  rw [num] at g
  change gaps C k (k+L) ≤ _ at g
  simp only [mul_add,sum_add_distrib] at g
  change _ ≤ _ + (_ + 23552 * (8 / (w:ℝ) * empty C (k+L)) + _) at g
  have constant : mass*(1+base w/(m:ℝ)) = mass +
      2*((32*(w:ℝ)+18432)/(m:ℝ))*mass + 2/(m:ℝ)*mass + 23552*(135006/(m:ℝ)*mass) := by
    unfold base; ring
  change _ ≤ mass*(1+base w/(m:ℝ)) + _
  rw [constant]
  simp only [price,mul_add,sum_add_distrib]
  have reshuffle (u : Finset α) : site u*(23552*cleanPrice C name marks L u) =
      23552*(site u*cleanPrice C name marks L u) := by ring
  simp_rw [reshuffle]; rw [← mul_sum]
  dsimp only [mass,m] at bad ⊢
  rw [mul_assoc,one_mul] at emptyPaid
  linarith only [id,g,det,d0,bad,emptyPaid]

end SharpPoolDensity
