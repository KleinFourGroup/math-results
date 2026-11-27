import ClosureSystems.ActualWindowEntropy
import ClosureSystems.WindowCoreAdvice
import ClosureSystems.LiftWindowCores
import ClosureSystems.WindowHubTransfer

/-! Count actual locally unassigned saturated sites across all windows.
Missing every local assignment implies missing each good global core
obtained by deleting one of the exposed elements of the lower site. -/
open Finset Real WindowCoreAdvice FacetSampleCores GoodCoreBudget RestrictedWindowOrder
open WindowHubTransfer LiftWindowCores
open scoped Classical
namespace GlobalWindowAdvice
variable {α : Type} [Fintype α] [DecidableEq α]
variable (P Q : Finset (Finset α)) (w : P → Q → ℝ)

noncomputable def advice (U : Finset α) (a g : ℕ) (ρ u : ℝ) (S : Finset P) :=
  ActualWindowEntropy.missed (row P U) (row Q U) (scaled P Q U w ρ) (cores a U) (ρ*u) g (restrictSites P U S)

theorem inside (U : Finset α) {a g j l : ℕ} (S : Finset P) {ρ u : ℝ} (pos : 0 ≤ ρ) (hu : 0 < u)
    (edge : ∀ p q, 0 < w p q → p.val⊆q.val) (rp : ∀ p∈P, #p=a+1)
    (sz : #U=l) (exposed : l+j=a+1) (p : row P U) (hp : p∈advice P Q w U a g ρ u S) :
    incl P U p∈S ∧ p.val \ U∈missedWindows p.val (good P Q w u a g (incl P U p)) j := by
  obtain ⟨sat,none⟩ := mem_filter.mp hp
  have sub : U⊆p.val := (mem_filter.mp p.property).2
  refine ⟨(mem_filter.mp sat).2,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sdiff_subset,?_⟩,?_⟩⟩
  · rw [card_sdiff_of_subset sub,rp _ (mem_filter.mp p.property).1,sz]; omega
  · intro y hy yes; apply none
    have uz : U⊆p.val.erase y := fun x hx => mem_erase.mpr ⟨fun eq =>
      (mem_sdiff.mp hy).2 (eq ▸ hx),sub hx⟩
    exact localEligible P Q w U (p.val.erase y) p pos hu edge uz yes

theorem total {a g l j : ℕ} (S : Finset P) {ρ u : ℝ} (pos : 0 ≤ ρ) (hu : 0 < u)
    (edge : ∀ p q, 0 < w p q → p.val⊆q.val) (rp : ∀ p∈P, #p=a+1) (exposed : l+j=a+1) :
    (∑ U ∈ WindowCoverWeights.windows α l, #(advice P Q w U a g ρ u S)) ≤
    ∑ p ∈ S, #(missedWindows p.val (good P Q w u a g p) j) := by
  let A := WindowCoverWeights.windows α l
  let D := fun U => advice P Q w U a g ρ u S
  let M := fun p : P => missedWindows p.val (good P Q w u a g p) j
  have each (U : Finset α) (hU : U∈A) : #(D U) ≤
      ∑ p ∈ S, if U⊆p.val ∧ p.val \ U∈M p then 1 else 0 := by
    rw [sum_boole]
    have sub : (D U).image (incl P U) ⊆ S.filter (fun p => U⊆p.val ∧ p.val \ U∈M p) := by
      intro p hp; obtain ⟨b,hb,rfl⟩ := mem_image.mp hp
      have res := inside P Q w U S pos hu edge rp (mem_powersetCard.mp hU).2 exposed b hb
      exact mem_filter.mpr ⟨res.1,(mem_filter.mp b.property).2,res.2⟩
    have inj : Function.Injective (incl P U) := fun x y e => Subtype.ext (congrArg (fun p : P => p.val) e)
    exact (card_image_of_injective (D U) inj).symm.le.trans (card_le_card sub)
  apply (sum_le_sum each).trans; rw [sum_comm]
  apply sum_le_sum; intro p _
  rw [sum_boole]
  apply card_le_card_of_injOn (fun U => p.val \ U)
  · intro U hU; exact (mem_filter.mp hU).2.2
  · intro U hu V hv eq
    have same := congrArg (fun a => p.val \ a) eq
    simpa only [Finset.sdiff_sdiff_eq_self (mem_filter.mp hu).2.1,Finset.sdiff_sdiff_eq_self (mem_filter.mp hv).2.1] using same

theorem bound {a g l j : ℕ} (S : Finset P) {ρ c u : ℝ} (pos : 0 ≤ ρ) (hu : 0 < u) (hc : 0 ≤ c)
    (rp : ∀ p∈P, #p=a+1) (rq : ∀ q∈Q, #q=a+2) (exposed : l+j=a+1)
    (hw : ∀ p q, 0 ≤ w p q) (cap : ∀ p q, w p q≤c) (col : ∀ q, CoreFlowMoment.incoming w q ≤ 1)
    (rowCap : ∀ p, CoreFlowMoment.outgoing w p ≤ 1) (edge : ∀ p q, 0 < w p q → p.val⊆q.val)
    (sat : ∀ p∈S, 1/2 ≤ CoreFlowMoment.outgoing w p) :
    (∑ U ∈ WindowCoverWeights.windows α l, (#(advice P Q w U a g ρ u S):ℝ)) ≤
      ((a+1).choose l:ℝ)*4*#Q*(2*(Fintype.card α:ℝ)*u+c+c^2*Fintype.card α*g+c^2*(Fintype.card α:ℝ)^2/(j+1)) := by
  have left := total P Q w S pos hu edge rp exposed (g := g)
  have right := WindowCoreAdvice.bound P Q w hu hc rp rq hw cap col rowCap edge S sat (g := g) (j := j)
  rw [← sum_div] at right
  have non : 0 < ((a+1).choose j:ℝ) := by exact_mod_cast Nat.choose_pos (by omega : j ≤ a+1)
  have bound := (div_le_iff₀ non).mp right
  have sym : (a+1).choose j=(a+1).choose l := by rw [← Nat.choose_symm (show j≤a+1 by omega),show a+1-j=l by omega]
  rw [sym] at bound
  have cmp : (∑ U ∈ WindowCoverWeights.windows α l, (#(advice P Q w U a g ρ u S):ℝ)) ≤
      ∑ p ∈ S, (#(missedWindows p.val (good P Q w u a g p) j):ℝ) := by exact_mod_cast left
  exact cmp.trans (bound.trans_eq (by ring))

end GlobalWindowAdvice
