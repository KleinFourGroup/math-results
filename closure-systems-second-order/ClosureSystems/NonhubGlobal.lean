import ClosureSystems.AtWindowGlobal
import ClosureSystems.NonhubWindow
import ClosureSystems.WindowFeeAverage
import ClosureSystems.GlobalWindowAdvice
import ClosureSystems.WindowSupportBounds
import ClosureSystems.AdjacentWindowScale

/-! Apply the finite Boolean window theorem to the restrictions of one
global flow, one global law and one ordering of the actual upper sites. -/
open Finset Real RestrictedWindowOrder WindowHubTransfer WindowCoverWeights WindowSupportBounds
open CoreFlowMoment WindowLeafPrices WindowHubLeaves SplitEntropy FarStarEntropy AdjacentWindowScale
open scoped Classical
namespace NonhubGlobal
open AtWindowGlobal
variable {α A : Type} [Fintype α] [DecidableEq α] [Fintype A]
variable (P Q : Finset (Finset α)) (w : P → Q → ℝ)

theorem applyWindow {n k : ℕ} (d : Design n k) (valid : d.Valid) (U : Finset α) (wu : U∈windows α d.l)
    (rp : ∀ p∈P, #p=k+1) (rq : ∀ q∈Q, #q=k+2) (ground : Fintype.card α ≤ n)
    (hw : ∀ p q, 0 ≤ w p q) (cap : ∀ p q, w p q≤d.c)
    (edge : ∀ p q, 0 < w p q → p.val⊆q.val)
    (b : Q → ℝ) (inc : ∀ q, incoming w q≤b q) (bh : ∀ q, b q≤1)
    (sel : A → Finset Q) (is : List Q) (nd : is.Nodup) (full : is.toFinset=univ)
    (m : A → ℝ) (hm : ∀ a, 0 ≤ m a) :
    ordered (fun q a => decide (q∈sel a)) (localWeight P Q w (slack P Q w b) d.ρ U)
      (is.filter (fun q => decide (U⊆q.val))) m ≤
    (∑ a,m a*((d.V*WindowFeeAverage.perLower d.cut n+4*(d.ρ*d.c+d.η*d.B)*log 2)*
      (#(restrictSites P U (hub w (sel a))ᶜ):ℝ)))+
    mass m*(d.V*WindowFeeAverage.fixed d.cut n+
      d.V*((#(restrictSites P U (light P Q w)):ℝ)*exp (-d.t)+
        (#(GlobalWindowAdvice.advice P Q w U k d.g d.ρ d.u (saturated P Q w)):ℝ)*log 2+
        (#(LiftWindowCores.cores k U):ℝ)*((d.draws:ℝ)*log 2+4/n))+
      (d.V*#(atypical P Q w U d.ρ b)+(∑ q : row Q U, slack P Q w b (incl Q U q)))*log 2)+
    d.V*d.t*(∑ a, m a*(#(restrictSites P U (light P Q w ∩ hub w (sel a))):ℝ))+
    (∑ a, m a*WindowRemainder.income (scaled P Q U w d.ρ) (hub (scaled P Q U w d.ρ) (restrictSites Q U (sel a))))*log 2 := by
  obtain ⟨hn,rank,ha,hg,hu,hc,hB,big,he,he1,_,small,samp,scale⟩ := valid
  let z := scaled P Q U w d.ρ
  let sl := fun q : row Q U => slack P Q w b (incl Q U q)
  let sets := fun a => restrictSites Q U (sel a)
  have pos := d.rescale
  have vn : 0 ≤ d.V := by unfold Design.V; linarith
  have nz (p q) : 0 ≤ z p q := mul_nonneg pos.le (hw _ _)
  have ent (p q) : z p q≤d.ρ*d.c := mul_le_mul_of_nonneg_left (cap _ _) pos.le
  have wid := width P Q w U rp rq (mem_powersetCard.mp wu).2 (show d.l+(d.j+1)=k+1+1 by omega) d.ρ pos edge
  have co (q : row Q U) : (∑ p, z p q) ≤ d.B :=
    (column (fun p => z p q) _ (wid q) (mul_nonneg pos.le hc) (fun p => nz p q) (fun p => ent p q)).trans (d.scaled_cap big)
  have ss (q : row Q U) : 0 ≤ sl q := sub_nonneg.mpr (inc _)
  have ww (q : row Q U) : weight z sl q≤d.V := by
    have non : 0 ≤ incoming w (incl Q U q) := sum_nonneg (fun p _ => hw p _)
    change b _-incoming w _ + _ ≤ 1+d.B; linarith only [bh (incl Q U q),non,co q]
  have hh (a : A) : hub z (sets a)=restrictSites P U (hub w (sel a)) := hub_eq P Q w U _ pos edge
  have cover (a : A) (p : row P U) (hp : p∈hub z (sets a)) :
      p∈restrictSites P U (light P Q w) ∨ p∈restrictSites P U (saturated P Q w) := by
    rw [hh] at hp
    rcases WindowSupportBounds.cover P Q w _ hw _ (mem_filter.mp hp).2 with l|r
    · exact Or.inl (mem_filter.mpr ⟨mem_univ _,l⟩)
    · exact Or.inr (mem_filter.mpr ⟨mem_univ _,r⟩)
  have loc := NonhubWindow.row (row P U) (row Q U) z sl sets (orderedRow Q U is)
    (nodup Q U is nd) (allSites Q U is full) m hm (restrictSites P U (light P Q w))
    (restrictSites P U (saturated P Q w)) (LiftWindowCores.cores k U) (t := d.t)
    (fun p hp => rp _ (mem_filter.mp hp).1) (fun q hq => rq _ (mem_filter.mp hq).1)
    (fun X hx => (mem_powersetCard.mp (mem_filter.mp hx).1).2)
    (fun p q zp => edge _ _ ((mul_pos_iff_of_pos_left pos).mp zp)) ground cover hn ha hg
    (mul_pos pos hu) vn nz wid ent co ss ww he he1 (mul_nonneg pos.le hc) (by linarith : 0≤d.B) small samp scale
  have eq (a : A) : restrictSites P U (light P Q w) ∩ hub z (sets a)=
      restrictSites P U (light P Q w ∩ hub w (sel a)) := by rw [hh]; ext p; simp [restrictSites]
  simp_rw [eq] at loc
  rw [← back Q U is,mapOrder]
  have bitEq : (fun (q : row Q U) a => decide (incl Q U q∈sel a))=(fun q a => decide (q∈sets a)) := by
    funext q a; simp [sets,restrictSites]
  have vEq : (fun q => localWeight P Q w (slack P Q w b) d.ρ U (incl Q U q))=weight z sl := by
    funext q; exact (weight_eq P Q U w _ _ q).symm
  rw [bitEq,vEq]
  have ch (a : A) : (hub z (sets a))ᶜ=restrictSites P U (hub w (sel a))ᶜ := by
    rw [hh]; ext p; simp [restrictSites]
  simp_rw [ch,WindowFeeAverage.fee_eq] at loc
  have price (v : ℝ) :
      d.V*(WindowFeeAverage.fixed d.cut n+WindowFeeAverage.perLower d.cut n*v)+
        4*(d.ρ*d.c+d.η*d.B)*v*log 2 =
      (d.V*WindowFeeAverage.perLower d.cut n+4*(d.ρ*d.c+d.η*d.B)*log 2)*v+
        d.V*WindowFeeAverage.fixed d.cut n := by ring
  simp_rw [price,mul_add] at loc
  simp only [sum_add_distrib,←sum_mul] at loc
  apply loc.trans_eq; dsimp only [atypical,GlobalWindowAdvice.advice,z,sl,sets,SplitEntropy.mass]
  ring_nf
  congr 1; apply sum_congr rfl; intro a _; ring
end NonhubGlobal
