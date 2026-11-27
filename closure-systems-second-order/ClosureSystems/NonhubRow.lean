import ClosureSystems.NonhubGlobal
import ClosureSystems.AdjacentRowFinite
import ClosureSystems.WindowFeeAverage

/-! The finite weighted entropy inequality for two actual partial adjacent
Boolean ranks. Every error is explicit and all weights, triggers and
surcharges refer to the same global law. -/
open Finset Real RestrictedWindowOrder WindowCoverWeights WindowHubTransfer WindowSupportBounds
open WindowAveraging CoreFlowMoment WindowHubLeaves SplitEntropy FarStarEntropy AdjacentWindowScale AtWindowGlobal
open scoped Classical
namespace NonhubRow
open AdjacentRowFinite
variable {α A : Type} [Fintype α] [DecidableEq α] [Fintype A]

theorem row (P Q : Finset (Finset α)) (w : P → Q → ℝ) {n k : ℕ} (d : Design n k)
    (v : d.Valid) (rp : ∀ p∈P, #p=k+1) (rq : ∀ q∈Q, #q=k+2) (ground : Fintype.card α≤n)
    (hw : ∀ p q, 0 ≤ w p q) (cap : ∀ p q, w p q≤d.c) (edge : ∀ p q, 0 < w p q → p.val⊆q.val)
    (b : Q → ℝ) (lo : ∀ q, 3/4≤b q) (hi : ∀ q, b q≤1) (inc : ∀ q, incoming w q≤b q)
    (rows : ∀ p, outgoing w p≤1) (sel : A → Finset Q) (is : List Q) (nd : is.Nodup)
    (full : is.toFinset=univ) (m : A → ℝ) (hm : ∀ a, 0 ≤ m a)
    (unit : ∀ p,outgoing w p=1) (equal : ∀ q,incoming w q=b q)
    (adv : ∀ U∈windows α d.l,GlobalWindowAdvice.advice P Q w U k d.g d.ρ d.u (saturated P Q w)=∅) :

    let M : ℝ := (k+2).choose d.l
    let N : ℝ := (k+1).choose d.l
    let K : ℝ := (Fintype.card α).choose k
    M*ordered (fun q a => decide (q∈sel a)) b is m ≤
      ((d.V*WindowFeeAverage.perLower d.cut n+4*(d.ρ*d.c+d.η*d.B)*log 2)*N)*
        (∑ a,m a*(#(hub w (sel a))ᶜ:ℝ))+
      mass m*(d.V*WindowFeeAverage.fixed d.cut n*((Fintype.card α).choose d.l:ℝ)+
        d.V*((k.choose d.l:ℝ)*K)*((d.draws:ℝ)*log 2+4/n)+
        d.V*(#Q*(2*M*exp (-((d.j+1:ℕ):ℝ)/(64*d.B^2))))*log 2)+
      M*(∑ a,m a*(#(hub w (sel a)):ℝ))*log 2 := by
  let W := windows α d.l
  let M : ℝ := (k+2).choose d.l
  let N : ℝ := (k+1).choose d.l
  let K : ℝ := (Fintype.card α).choose k
  let F := d.V*WindowFeeAverage.perLower d.cut n+4*(d.ρ*d.c+d.η*d.B)*log 2
  let sl := slack P Q w b
  have sl0 (q) : sl q=0 := by simp [sl,slack,equal]
  have lightEq : light P Q w=∅ := by ext p; simp [light,unit]; norm_num
  have null (U : Finset α) : restrictSites P U ∅=∅ := by ext p; simp [restrictSites]
  have nz (U : Finset α) (T : Finset P) :
      restrictSites P U (light P Q w ∩ T)=∅ := by rw [lightEq,empty_inter,null]
  have each (U : Finset α) (hu : U∈W) := NonhubGlobal.applyWindow P Q w d v U hu rp rq ground hw cap edge b inc hi sel is nd full m hm
  have simple (U) (hu : U∈W) :
      ordered (fun q a => decide (q∈sel a)) (localWeight P Q w sl d.ρ U) (is.filter (fun q => decide (U⊆q.val))) m ≤
      F*(∑ a,m a*(#(restrictSites P U (hub w (sel a))ᶜ):ℝ))+
      mass m*(d.V*WindowFeeAverage.fixed d.cut n+
        d.V*(#(LiftWindowCores.cores k U):ℝ)*((d.draws:ℝ)*log 2+4/n)+
        d.V*(#(atypical P Q w U d.ρ b):ℝ)*log 2)+
      (∑ a,m a*WindowRemainder.income (scaled P Q U w d.ρ) (hub (scaled P Q U w d.ρ) (restrictSites Q U (sel a))))*log 2 := by
    have h := each U hu
    simp only [lightEq,empty_inter,null,adv U hu,card_empty,Nat.cast_zero,zero_mul,zero_add,mul_zero,
      show ∀ q,slack P Q w b q=0 from sl0,sum_const_zero,add_zero] at h
    dsimp only [F]; rw [mul_sum]
    apply h.trans_eq; congr 2
    · apply sum_congr rfl; intro a _; ring
    · ring
  have total := sum_le_sum (s:=W) simple
  have rank := v.2.1
  have sr := d.ratio rank
  have entropy := WindowCoverWeights.entropy P Q w rp rq
    (fun p q ne => edge p q (lt_of_le_of_ne (hw p q) ne.symm)) hw sl (fun q => (sl0 q).symm ▸ le_rfl)
    d.rescale.le sr (fun q a => decide (q∈sel a)) is m hm
  have beq : (fun q => sl q+∑ p,w p q)=b := by funext q; rw [sl0,zero_add,←equal]; rfl
  rw [beq] at entropy
  have mon := entropy.trans total
  have csum := WindowAveraging.coreCards (α:=α) k d.l
  have ns : (∑ U∈W,∑ a,m a*(#(restrictSites P U (hub w (sel a))ᶜ):ℝ))=
      N*(∑ a,m a*(#(hub w (sel a))ᶜ:ℝ)) := by
    rw [average]; dsimp only [W]; simp_rw [restricted P rp d.l]; rw [mul_sum]
    apply sum_congr rfl; intro a _; dsimp [N]; ring
  have us : (∑ U∈W,∑ a,m a*WindowRemainder.income (scaled P Q U w d.ρ)
      (hub (scaled P Q U w d.ρ) (restrictSites Q U (sel a))))=M*(∑ a,m a*(#(hub w (sel a)):ℝ)) := by
    rw [average]; dsimp only [W]; simp_rw [WindowAveraging.income P Q w rp d.l _ d.rescale hw edge,sr]
    change (∑ a,m a*(M*∑ p∈hub w (sel a),outgoing w p))=_
    simp_rw [unit]; simp only [sum_const,nsmul_eq_mul,mul_one]; rw [mul_sum]; apply sum_congr rfl; intro a _; ring
  have bad := WindowFeeAverage.atypTotal P Q w d v rp rq hw cap edge b (fun q => (inc q).trans (hi q)) lo
  have vv : 0≤d.V := by unfold Design.V; linarith only [v.2.2.2.2.2.2.1]
  have cost := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left bad vv) (log_nonneg (by norm_num : (1:ℝ)≤2))) (mass_nonneg hm)
  have wc : #W=(Fintype.card α).choose d.l := by simp [W,windows]
  simp only [sum_add_distrib,←mul_sum,←sum_mul,sum_const,nsmul_eq_mul,ns,us,wc] at mon
  change (∑ U∈W,(#(LiftWindowCores.cores k U):ℝ))=_ at csum
  rw [csum] at mon
  change M*ordered _ b is m ≤ F*N*_+_+_
  dsimp only [W,M,N,K,F] at *; linarith only [mon,cost]
end NonhubRow
