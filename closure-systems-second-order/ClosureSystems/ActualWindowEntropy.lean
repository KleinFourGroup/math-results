import ClosureSystems.WindowMaskPayment
import ClosureSystems.FirstGoodCore
import ClosureSystems.BooleanLeafMatching
import ClosureSystems.BooleanCoreGraph
import ClosureSystems.WindowRemainder

/-! Finite weighted neighboring-row entropy in one actual Boolean window.
Both the mask price and the matching price are derived from the actual
facets. No vertex degree, prediction, or matching certificate is assumed. -/
open Finset Real SplitEntropy FarStarEntropy WindowHubLeaves WindowLeafPrices BooleanCoreGraph
open scoped Classical
namespace ActualWindowEntropy
variable {α A : Type} [Fintype α] [DecidableEq α] [Fintype A]

noncomputable def missed (P Q : Finset (Finset α)) (z : P → Q → ℝ) (core : Finset (Finset α))
    (u : ℝ) (g : ℕ) (S : Finset P) := FirstGoodCore.advice (fun i : core => carrier P i.val)
      (fun i => adjacent P Q z u i.val) g S

theorem row (P Q : Finset (Finset α)) (z : P → Q → ℝ) (slack : Q → ℝ) (sel : A → Finset Q)
    (is : List Q) (nd : is.Nodup) (allq : is.toFinset=univ) (m : A → ℝ) (hm : ∀ a, 0 ≤ m a)
    (L S : Finset P) (core : Finset (Finset α)) {k n a s j g : ℕ} {C B V t η u : ℝ}
    (rp : ∀ p∈P, #p=k+1) (rq : ∀ q∈Q, #q=k+2) (sz : ∀ X∈core, #X=k)
    (edge : ∀ p q, 0 < z p q → p.val⊆q.val) (ground : Fintype.card α ≤ n)
    (cover : ∀ a p, p∈hub z (sel a) → p∈L ∨ p∈S)
    (hn : 2 ≤ n) (ha : 1 ≤ a) (hg : 0 < g) (hu : 0 < u) (hV : 0 ≤ V)
    (hz : ∀ p q, 0 ≤ z p q) (width : ∀ q, #(univ.filter (fun p => 0 < z p q)) ≤ s)
    (entry : ∀ p q, z p q≤C) (col : ∀ q, (∑ p, z p q)≤B) (hs : ∀ q, 0 ≤ slack q)
    (cap : ∀ q, weight z slack q≤V)
    (he : 0 ≤ η) (he1 : η≤1) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (small : C*a+η*B≤1/4) (sample : 4*(n:ℝ)*log n ≤ (j:ℝ)*g)
    (scale : V*((2*log n)/(g:ℝ))*(2*s) ≤ u*(η*log 2)) :
    ordered (fun q a => decide (q∈sel a)) (weight z slack) is m ≤
      mass m*(V*BooleanLeafMatching.fee #P a n+4*(C+η*B)*#P*log 2+
      V*((#L:ℝ)*exp (-t)+(#(missed P Q z core u g S):ℝ)*log 2+
        (#core:ℝ)*((j:ℝ)*log 2+4/n))+
      ((∑ q, slack q)+V*#(WindowRemainder.atyp z slack))*log 2)+
      V*t*(∑ a, m a*(#(L ∩ hub z (sel a)):ℝ))+
      (∑ a, m a*WindowRemainder.income z (hub z (sel a)))*log 2 := by
  let ca := fun i : core => carrier P i.val
  let ne := fun i : core => adjacent P Q z u i.val
  let G := FirstGoodCore.assigned ca ne g S
  let D := missed P Q z core u g S
  let f := fun a => hub z (sel a)
  have all (a : A) (p : P) (hp : p∈f a) : p∈L ∨ p∈D ∨ ∃ i, ∃ v : G i, v.val.val=p := by
    rcases cover a p hp with l|r
    · exact Or.inl l
    · exact Or.inr (FirstGoodCore.cover ca ne g S p r)
  have mask := WindowMaskPayment.payment (t := t) z f m hm L D ca G ne
    (FirstGoodCore.injective ca ne g S) all hn hg hu hV hz width
    (fun i => (BooleanCoreGraph.size P i.val (sz i.val i.property) rp).trans ground)
    (FirstGoodCore.degree ca ne g S)
    (fun i p _ b hb => BooleanCoreGraph.head P Q z u i.val p b hb) sample scale
  have bits := WindowEntropyBudget.budget z slack sel is nd allq m hm a hz entry col hs cap hV he he1 hC hB small
    (BooleanLeafMatching.bound P Q z rp rq edge ground (by omega) ha)
  have cancel := WindowRemainder.cancel z f m slack η V
  have cl := congrArg (fun v : ℝ => v*log 2) cancel
  simp only [Fintype.card_coe] at mask bits
  dsimp only [f,D] at mask cl
  linarith only [bits,mask,cl]

end ActualWindowEntropy
