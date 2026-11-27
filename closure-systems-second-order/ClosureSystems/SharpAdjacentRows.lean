import ClosureSystems.AdjacentRowFinite
import ClosureSystems.AdjacentErrorBudget
import ClosureSystems.PolynomialWindowPrices

/-! The neighboring-row entropy inequality with its parameters supplied,
pointwise row-size cost and square-root-band summable remainder. -/
open Finset Real FarStarEntropy SplitEntropy CoreFlowMoment WindowHubLeaves
open WindowSupportBounds PolynomialWindowScales PolynomialWindowPrices
open scoped Classical
namespace SharpAdjacentRows
variable {α A : Type} [Fintype α] [DecidableEq α] [Fintype A]

noncomputable def constant (B : ℕ) : ℝ := 1500000*((B:ℝ)+1)^2

theorem row (P Q : Finset (Finset α)) (w : P → Q → ℝ) {n k B : ℕ}
    (ground : Fintype.card α=n) (b1 : 1 ≤ B) (large : (threshold B)^100 ≤ n)
    (low : n ≤ 3*(k+1)) (high : n ≤ 3*(n-(k+2))) (rn : k+2 ≤ n)
    (rp : ∀ p∈P, #p=k+1) (rq : ∀ q∈Q, #q=k+2)
    (hw : ∀ p q, 0 ≤ w p q) (cap : ∀ p q, w p q ≤ (B:ℝ)/n)
    (edge : ∀ p q, 0<w p q → p.val⊆q.val)
    (b : Q → ℝ) (lo : ∀ q, 3/4 ≤ b q) (hi : ∀ q, b q ≤ 1)
    (inc : ∀ q, incoming w q ≤ b q) (org : ∀ p, outgoing w p ≤ 1)
    (sel : A → Finset Q) (is : List Q) (nd : is.Nodup) (full : is.toFinset=univ)
    (m : A → ℝ) (hm : ∀ a, 0 ≤ m a) :
    ordered (fun q a => decide (q∈sel a)) b is m  ≤ 
     (mass m*(∑ q : Q,(b q-incoming w q))+
       (∑ a,m a*((∑ p∈hub w (sel a),outgoing w p)+(#(light P Q w ∩ hub w (sel a)):ℝ)/8)))*log 2+
     mass m*(20*(1+(B:ℝ))*constant B*((#P:ℝ)+#Q)/n+
       27*(1+(B:ℝ))*constant B*(n.choose (n/2):ℝ)/((n:ℝ)*sqrt n)) := by
  let d := design B n k
  have mid : n ≤ 3*(k+2) := by omega
  have vd := PolynomialWindowValid.valid b1 large mid rn
  have fees := prices b1 large mid rn
  have loc := AdjacentRowFinite.row P Q w d vd rp rq ground.le hw cap edge b lo hi inc org sel is nd full m hm
  have br : (1:ℝ) ≤ B := by exact_mod_cast b1
  have br' : 1 ≤ d.B := br
  have coeff : 1 ≤ constant B := by unfold constant; nlinarith only [br,sq_nonneg (B:ℝ)]
  obtain ⟨hn,rank,_,_,_,_,_,_,_,_,small,_⟩ := vd
  obtain ⟨s2,_,_⟩ := width_props (bounds B n large) b1 mid
  have sz : 2 ≤ d.j+1 := by change 2 ≤ width B (root n)-1+1; omega
  have bEq : d.B=(B:ℝ) := rfl
  obtain ⟨mat,few,lgt,adv,typ,fx,cr⟩ := fees
  have above : 1400000*(B:ℝ) ≤ constant B ∧ 2*(B:ℝ) ≤ constant B ∧ 4*(2+(B:ℝ)+2*(B:ℝ)^2) ≤ constant B ∧ 104 ≤ constant B := by
    unfold constant; refine ⟨?_,?_,?_,?_⟩ <;> nlinarith only [br,sq_nonneg (B:ℝ)]
  obtain ⟨m1,m2,m3,m4⟩ := above
  have sub : #(light P Q w) ≤ #P := by simpa [light] using (card_filter_le (s:= (univ : Finset P)) (p:=fun p => 0<outgoing w p ∧ outgoing w p ≤ 1/2))
  have err := AdjacentErrorBudget.sum (p:=#P) (q:=#Q) d (by omega) rank sz rn low high br' sub (constant B) coeff
    (mat.trans m1) (few.trans m2) (lgt.trans coeff) (adv.trans m3) (typ.trans coeff)
    (fx.trans (mul_le_mul_of_nonneg_right m4 (sqrt_nonneg _)))
    (cr.trans (mul_le_mul_of_nonneg_right (show 5 ≤ constant B by linarith) (sqrt_nonneg _)))
  rw [ground] at loc
  exact loc.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left err (mass_nonneg hm)))

end SharpAdjacentRows
