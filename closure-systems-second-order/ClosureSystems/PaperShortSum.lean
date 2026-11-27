import ClosureSystems.ShortGapStars
import ClosureSystems.PaperDyadSum

/-! Aggregate short gaps by their actual source. All three mark lengths use
the same mark set as the long-gap cleanup. -/
open Finset ChainModel StoppedDyadCharge AcquiredPointLift ChangingWitnesses
open CleanupRequirements BadPivotFuture PropVDyadic
open scoped Classical
namespace PaperShortSum
variable {α : Type*} [Fintype α] [DecidableEq α]

noncomputable def site (u : Finset α) := count (fun τ => pre τ #u=u)
noncomputable def shortPrice (C : Family α) (name : Finset α → α) (marks : Finset α → Finset α)
    (u : Finset α) :=
    (#(centers name (marks u) u):ℝ)*(3/((Fintype.card α-#u:ℕ):ℝ)) +
      ∑ q ∈ plain C name (marks u) u, 1/((Fintype.card α-#u).choose (#q-#u):ℝ)

theorem sum (C : Family α) (name : Finset α → α) (marks : Finset α → Finset α)
    (hout : ∀ u ∈ C, name u ∉ u) {k L w : ℕ} (even : Fintype.card α=2*k)
    (hsq : L^2≤Fintype.card α) (hw : 16≤w) (hL : 8*w≤L)
    (ranks : ∀ u ∈ C, k≤#u ∧ #u≤k+L) :
    (∑ a ∈ Icc k (k+L), count (fun τ => pre τ a ∈ C ∧
      ∃ i ∈ Ioc a (a+ell k (8*w) a), pre τ i ∈ C)) ≤
    ∑ u ∈ C, site u * (((ell k (8*w) #u:ℕ):ℝ)/((Fintype.card α-#u:ℕ):ℝ) + shortPrice C name marks u) := by
  have small : 128*L≤Fintype.card α := by nlinarith [Nat.mul_le_mul_right L (show 128≤L by omega)]
  let price := fun u : Finset α => site u * (((ell k (8*w) #u:ℕ):ℝ)/((Fintype.card α-#u:ℕ):ℝ) +
    shortPrice C name marks u)
  have nonneg (u : Finset α) (_ : u ∈ C) : 0≤price u := by unfold price site count shortPrice; positivity
  apply le_trans _ (sum_levels_le C (Icc k (k+L)) price nonneg)
  apply sum_le_sum
  intro a ha
  obtain ⟨apos,lim,_,_⟩ := ell_ok (m := Fintype.card α) (lo := k) (H := k+L) (w := w)
    (by omega) (by omega) (by omega) (by omega) a ha
  let P := fun τ : Ordering α => pre τ a ∈ C ∧ ∃ i ∈ Ioc a (a+ell k (8*w) a), pre τ i ∈ C
  change count P ≤ _
  rw [sum_sites (C.filter (fun u => #u=a)) a P (fun τ h =>
    mem_filter.mpr ⟨h.1,card_pre τ (by omega)⟩)]
  apply sum_le_sum
  intro u hu
  obtain ⟨hc,eq⟩ := mem_filter.mp hu
  subst a
  have hi := (ranks u hc).2
  have start := ShortGapStars.source C name u (marks u) (hout u hc) (H := #u+ell k (8*w) #u)
    (by omega) lim (by omega)
  have sub : count (fun τ => pre τ #u=u ∧ P τ) ≤
      count (fun τ => pre τ #u=u ∧ hit C #u (#u+ell k (8*w) #u) (pre τ)) :=
    by
      unfold count
      apply Nat.cast_le.mpr
      apply card_le_card
      intro τ hτ
      obtain ⟨mem,h⟩ := mem_filter.mp hτ
      exact mem_filter.mpr ⟨mem,h.1,h.2.2⟩
  apply (sub.trans start).trans
  apply mul_le_mul_of_nonneg_left _ (by unfold count; positivity)
  unfold shortPrice
  rw [← add_assoc,Nat.add_sub_cancel_left]
  apply add_le_add le_rfl
  exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => by positivity)

end PaperShortSum
