import ClosureSystems.FacetPartnerCores
import ClosureSystems.CoreMissCount

/-! Saturated lower sites not assigned a good core in their sampled
window. Both the small-column and the few-good-core cases are paid by
the reciprocal two-incidence moments on the same flow. -/
open Finset CoreFlowMoment CorePartnerMass FacetPartnerCores CoreMissCount
open scoped Classical
namespace GoodCoreBudget
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (P Q : Finset (Finset α)) (w : P → Q → ℝ)

noncomputable def good (u : ℝ) (a g : ℕ) (p : P) :=
  (p.val.powersetCard a).filter (fun Z => g ≤ #(atCore P Q w u p Z))

lemma pairs {a g : ℕ} {u : ℝ} (hu : 0 < u) (rp : ∀ p ∈ P, #p=a+1)
    (rq : ∀ q ∈ Q, #q=a+2) (edge : ∀ p q, 0 < w p q → p.val⊆q.val) (p : P) :
    (∑ q, #(partners w u p q)) ≤ (a+1)*g+Fintype.card α*#(good P Q w u a g p) := by
  rw [count P Q w u hu rp rq edge p]
  let C := p.val.powersetCard a
  let G := good P Q w u a g p
  have nC : #C=a+1 := by simp [C,rp _ p.property,Nat.choose_succ_self_right]
  have each (Z : Finset α) (hZ : Z∈C) : #(atCore P Q w u p Z) ≤ g+(if Z∈G then Fintype.card α else 0) := by
    by_cases z : Z∈G
    · have d := degree P Q w u rp p (mem_powersetCard.mp hZ).2
      simp [z]; omega
    · have low : ¬g ≤ #(atCore P Q w u p Z) := fun h => z (mem_filter.mpr ⟨hZ,h⟩)
      simp [z]; omega
  apply (sum_le_sum each).trans_eq
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,nC,← sum_filter]
  have h : C.filter (fun Z => Z∈G)=G := by
    ext Z; rw [mem_filter]; exact ⟨And.right,fun z => ⟨(mem_filter.mp z).1,z⟩⟩
  rw [h,sum_const,nsmul_eq_mul]
  simp [G,mul_comm]

theorem missed_saturated {n a g j : ℕ} {c u : ℝ} (hu : 0 < u) (hc : 0 ≤ c)
    (ground : Fintype.card α=n) (rp : ∀ p ∈ P, #p=a+1) (rq : ∀ q ∈ Q, #q=a+2)
    (hw : ∀ p q, 0 ≤ w p q) (cap : ∀ p q, w p q ≤ c)
    (col : ∀ q, incoming w q ≤ 1) (row : ∀ p, outgoing w p ≤ 1)
    (edge : ∀ p q, 0 < w p q → p.val⊆q.val)
    (nd : ∀ q, #(univ.filter (fun p => 0 < w p q)) ≤ n)
    (nr : ∀ p, #(univ.filter (fun q => 0 < w p q)) ≤ n)
    (G : Finset P) (sat : ∀ p ∈ G, 1/2 ≤ outgoing w p) :
    (∑ p ∈ G, probability (p.val.powersetCard a) (good P Q w u a g p) j) ≤
      4*(#Q:ℝ)*(2*n*u+c+c^2*n*g+c^2*(n:ℝ)^2/(j+1)) := by
  let ε : ℝ := 2*n*u+c+c^2*n*g
  let fee : ℝ := ε+c^2*(n:ℝ)^2/(j+1)
  have eps : 0 ≤ ε := by dsimp [ε]; positivity
  have fee0 : 0 ≤ fee := by dsimp [fee]; positivity
  have oneSite (p : P) (pg : p∈G) :
      probability (p.val.powersetCard a) (good P Q w u a g p) j ≤ (1/moment w p)*fee := by
    let C := p.val.powersetCard a
    let Z := good P Q w u a g p
    let t := probability C Z j
    have sz : #C=a+1 := by simp [C,rp _ p.property,Nat.choose_succ_self_right]
    have len : a+1≤n := by rw [← ground,← rp _ p.property]; exact p.val.card_le_univ
    have h := CorePartnerMass.bound w hu hc hw cap col nd p (row p) (nr p)
    have pairsNat := pairs P Q w hu rp rq edge p (g := g)
    rw [ground] at pairsNat
    have pairsReal : (∑ q, (#(partners w u p q):ℝ)) ≤ (n:ℝ)*g+n*(#Z:ℝ) := by
      exact_mod_cast pairsNat.trans (Nat.add_le_add_right (Nat.mul_le_mul_right g len) _)
    have ap : moment w p ≤ ε+c^2*n*(#Z:ℝ) := by
      dsimp [ε]; linarith only [h,mul_le_mul_of_nonneg_left pairsReal (sq_nonneg c)]
    have t0 : 0 ≤ t := by unfold t probability; positivity
    have t1 : t ≤ 1 := le_one C Z j
    have zt := weighted C Z (filter_subset ..) j
    rw [sz] at zt
    have jpos : 0 ≤ (j:ℝ)+1 := by positivity
    have zm : (#Z:ℝ)*t ≤ (n:ℝ)/(j+1) :=
      zt.trans (div_le_div_of_nonneg_right (by exact_mod_cast len) jpos)
    have mp := (per w hw (sat p pg)).1
    change t ≤ (1/moment w p)*fee
    rw [one_div,← div_eq_inv_mul,le_div_iff₀ mp]
    dsimp [fee]
    have tp := mul_le_mul_of_nonneg_right ap t0
    have e := mul_le_mul_of_nonneg_left t1 eps
    have cp := mul_le_mul_of_nonneg_left zm (show 0≤c^2*(n:ℝ) by positivity)
    ring_nf at tp e cp ⊢
    linarith only [tp,e,cp]
  have h := sum_le_sum oneSite
  rw [← sum_mul] at h
  apply h.trans
  have s := reciprocal w hw G sat
  rw [Fintype.card_coe] at s
  exact mul_le_mul_of_nonneg_right s fee0

end GoodCoreBudget
