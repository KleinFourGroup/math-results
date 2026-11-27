import ClosureSystems.WindowHubTransfer
import ClosureSystems.LiftWindowCores

/-! Exact global multiplicities of sites, core graphs, and hub charges. -/
open Finset Real RestrictedWindowOrder WindowCoverWeights WindowHubTransfer LiftWindowCores
open scoped Classical
namespace WindowAveraging
variable {α : Type} [Fintype α] [DecidableEq α]

theorem siteSum (P : Finset (Finset α)) {r : ℕ} (rp : ∀ p∈P, #p=r)
    (l : ℕ) (T : Finset P) (f : P → ℝ) :
    (∑ U ∈ windows α l, ∑ p ∈ T, if U⊆p.val then f p else 0)=(r.choose l:ℝ)*(∑ p ∈ T, f p) := by
  rw [sum_comm,mul_sum]; apply sum_congr rfl; intro p _
  rw [weighted_windows,rp _ p.property]

theorem restricted (P : Finset (Finset α)) {r : ℕ} (rp : ∀ p∈P, #p=r)
    (l : ℕ) (T : Finset P) :
    (∑ U ∈ windows α l, (#(restrictSites P U T):ℝ))=(r.choose l:ℝ)*#T := by
  have atom (U : Finset α) : (#(restrictSites P U T):ℝ)=
      ∑ p ∈ T, if U⊆p.val then (1:ℝ) else 0 := by
    simpa using restrictSum P U T (fun _ => (1:ℝ))
  simp_rw [atom]; rw [siteSum P rp]; simp

theorem rowCards (P : Finset (Finset α)) {r : ℕ} (rp : ∀ p∈P, #p=r) (l : ℕ) :
    (∑ U ∈ windows α l, (#(row P U):ℝ))=(r.choose l:ℝ)*#P := by
  have eq (U : Finset α) : restrictSites P U univ=univ := by ext; simp [restrictSites]
  have h := restricted P rp l univ
  simpa only [eq,card_univ,Fintype.card_coe] using h

theorem coreCards (a l : ℕ) :
    (∑ U ∈ windows α l, (#(cores a U):ℝ))=(a.choose l:ℝ)*((Fintype.card α).choose a:ℝ) := by
  have h := rowCards (windows α a) (fun p hp => (mem_powersetCard.mp hp).2) l
  simpa only [windows,cores,row,card_powersetCard,card_univ] using h

theorem income (P Q : Finset (Finset α)) (w : P → Q → ℝ) {r : ℕ} (rp : ∀ p∈P, #p=r)
    (l : ℕ) (T : Finset Q) {ρ : ℝ} (pos : 0 < ρ) (hw : ∀ p q, 0 ≤ w p q)
    (edge : ∀ p q, 0 < w p q → p.val⊆q.val) :
    (∑ U ∈ windows α l, WindowRemainder.income (scaled P Q U w ρ)
      (WindowHubLeaves.hub (scaled P Q U w ρ) (restrictSites Q U T))) =
      ρ*(r.choose l:ℝ)*(∑ p ∈ WindowHubLeaves.hub w T, ∑ q, w p q) := by
  simp_rw [income_eq P Q w _ T pos hw edge]; rw [← mul_sum,siteSum P rp,mul_assoc]

end WindowAveraging
