import ClosureSystems.PoolRankAllowance
/-! Splitting a cleaned pool into its even and odd ranks removes every
adjacent exception. Each part has at most two expected chain visits,
so their union has at most four middle levels' worth of sites. -/
open Finset ChainModel PoolChain StoppedDyadCharge ChangingWitnesses AcquiredPointLift
open PaperLongLevel PoolDensityIdentity PaperShortSum
open scoped Classical
namespace CoarsePoolSize
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem bound (C : Family α) (name : Finset α → α) {k L : ℕ}
    (ev : Fintype.card α=2*k) (big : 1024≤Fintype.card α) (sq : L^2≤Fintype.card α)
    (ranks : ∀ u∈C,k≤#u ∧ #u≤k+L) (outside : ∀ u∈C,name u∉u)
    (far : ∀ u∈C,256*#(midExc C (fun p => some (name p)) u) ≤ (Fintype.card α)^2) :
    #C ≤ 4*(Fintype.card α).choose k := by
  let n := Fintype.card α
  let lab := fun p => some (name p)
  have len : 2*L≤n := by dsimp [n]; by_cases h : L≤2 <;> nlinarith
  have top : k+L≤n := by dsimp [n] at *; omega
  have two (S : Family α) (sub : S⊆C) (par : ∀ p∈S,∀ q∈S,#p+1≠#q) : #S≤2*n.choose k := by
    have ret := NestedWitnessVariance.restart S lab ev big sq (fun p hp => ranks p (sub hp))
      (fun p hp y hy => (Option.some.inj hy) ▸ outside p (sub hp))
      (fun p hp => by
        have z : badUp S lab p=∅ := eq_empty_iff_forall_notMem.mpr (fun q hq =>
          par p hp q (mem_filter.mp (mem_filter.mp hq).1).1 (mem_filter.mp hq).2.symm)
        simp [z])
      (fun p hp => by
        apply le_trans _ (far p (sub hp)); apply Nat.mul_le_mul_left; apply card_le_card
        intro q hq; simp only [midExc,exc,mem_filter] at hq ⊢
        exact ⟨⟨sub hq.1.1,hq.1.2⟩,hq.2⟩)
    have mass := VarianceSourceSum.site_mass S top (fun p hp => (ranks p (sub hp)).2)
      (by norm_num : (1/2:ℝ)<1) ret
    have sum := PoolRankAllowance.by_rank S (fun _ => 1) top (fun p hp => ranks p (sub hp))
    simp only [mul_one] at sum
    change (∑ p∈S,site p) ≤ _ at mass
    rw [sum] at mass
    have inc := PoolDensityIdentity.inc S top (fun p hp => ranks p (sub hp))
    let K : ℝ := n.choose k
    have mid (a : ℕ) : (n.choose a:ℝ) ≤ K := by
      apply Nat.cast_le.mpr; have h := Nat.choose_le_middle (n:=n) (r:=a)
      simpa only [show n/2=k by dsimp [n]; omega] using h
    have sum' := sum_le_sum (s:=Icc k (k+L)) (fun a _ =>
      mul_le_mul_of_nonneg_left (mid a) (show 0 ≤ live S a by unfold live count; positivity))
    rw [←sum_mul] at sum'
    change (∑ a∈Icc k (k+L),live S a*(n.choose a:ℝ)) = (#S:ℝ)*(n.factorial:ℝ) at inc
    rw [inc] at sum'
    have fac : (0:ℝ)<n.factorial := by exact_mod_cast Nat.factorial_pos _
    change (∑ a∈Icc k (k+L),live S a) ≤ (n.factorial:ℝ)/(1-1/2) at mass
    have m := mul_le_mul_of_nonneg_right mass (show 0≤K by positivity)
    have cmp : (#S:ℝ) ≤ 2*K := by
      apply le_of_mul_le_mul_right _ fac; apply sum'.trans (m.trans _); ring_nf; rfl
    dsimp [K] at cmp
    exact_mod_cast cmp
  let P := fun p : Finset α => #p%2=0
  have e := two (C.filter P) (filter_subset _ _) (fun p hp q hq => by
    have a := (mem_filter.mp hp).2; have b := (mem_filter.mp hq).2; dsimp [P] at a b; omega)
  have o := two (C.filter (fun p => ¬P p)) (filter_subset _ _) (fun p hp q hq => by
    have a := (mem_filter.mp hp).2; have b := (mem_filter.mp hq).2; dsimp [P] at a b; omega)
  have both := card_filter_add_card_filter_not (s:=C) P
  change #C ≤ 4*n.choose k
  omega

end CoarsePoolSize
