import ClosureSystems.CleanupRequirements

/-! Price all same-label cleanup events at a given visited source over every
dyadic height at once. The summation over discarded stars is over centres,
including when several upper sites belong to one discarded star. -/
open Finset ChainModel StoppedDyadCharge AcquiredPointLift ChangingWitnesses
open CleanupRequirements PaperVarianceBand
open scoped Classical
namespace CleanupPrice
variable {α : Type*} [Fintype α] [DecidableEq α]

def included (C : Family α) (u S : Finset α) (t : ℕ) (τ : Ordering α) :=
  pre τ #u=u ∧ S ⊆ pre τ t ∧ pre τ t ∈ C

theorem atom (C : Family α) {u S : Finset α} (us : u ⊆ S) {d k L w : ℕ}
    (sz : #S=#u+(2+d)) (klo : k ≤ #u) (hw : 4 ≤ w) (hl : 8*w ≤ L)
    (hg : k+L ≤ Fintype.card α) (ts : Finset ℕ) (ht : ∀ t ∈ ts, t ≤ k+L)
    {r : ℝ} (hr : r<1) (ret : Returns C 0 (k+L) r) :
    ∑ t ∈ ts, (Fintype.card α:ℝ)/(scale k w t:ℝ)^2 * count (included C u S t) ≤
      count (fun τ => pre τ #u=u) * (cap (Fintype.card α) #u L 2 d/(1-r)) := by
  let wgt (t : ℕ) := (Fintype.card α:ℝ)/(scale k w t:ℝ)^2
  let I := Icc (#u+(2+d)) (k+L)
  have no (t : ℕ) (h : t ∈ ts) (small : t ∉ I) : count (included C u S t)=0 := by
    have below : t < #S := by
      have := ht t h; simp only [I, mem_Icc,not_and] at small; omega
    have empty (τ : Ordering α) : ¬included C u S t τ := by
      intro hit
      have le := card_le_card hit.2.1
      rw [card_pre τ ((ht t h).trans hg)] at le
      omega
    simp [count,empty]
  have bound := stopped_charge C us rfl sz (le_refl _) hg (fun _ => True)
    (fun _ _ _ => Iff.rfl) (scale k w) (fun t h => by
      obtain ⟨hz,hmax,sep⟩ := z_bounds hw hl (mem_Icc.mp h).2
      exact ⟨by omega,by omega,hmax⟩) hr (fun q hq _ => ret q hq (Nat.zero_le _))
  simp only [true_and,and_true] at bound
  have eq (t : ℕ) : count (fun τ => pre τ #u=u ∧ S ⊆ pre τ t ∧ pre τ t ∈ C) =
      count (included C u S t) := count_congr _ _ (fun _ => Iff.rfl)
  simp only [eq] at bound
  apply le_trans _ bound
  change ∑ t ∈ ts, wgt t*count (included C u S t) ≤ ∑ t ∈ I, wgt t*count (included C u S t)
  calc
    _ = ∑ t ∈ ts.filter (· ∈ I), wgt t*count (included C u S t) := by
      symm; apply sum_subset (filter_subset ..)
      intro t ht' absent
      rw [no t ht' (fun hi => absent (mem_filter.mpr ⟨ht',hi⟩)),mul_zero]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun _ h => (mem_filter.mp h).2)
      (fun _ _ _ => by unfold wgt count; positivity)

def event (C : Family α) (name : Finset α → α) (u : Finset α) (t : ℕ) (τ : Ordering α) :=
  pre τ #u=u ∧ pre τ t ∈ C ∧ name u ∈ pre τ t ∧ ∃ q ∈ violates C name u, q ⊆ pre τ t

theorem source (C : Family α) (name : Finset α → α) (marks u : Finset α)
    (hx : name u ∉ u) {k L w : ℕ} (klo : k ≤ #u) (hw : 4 ≤ w) (hl : 8*w ≤ L)
    (hg : k+L ≤ Fintype.card α) (ts : Finset ℕ) (ht : ∀ t ∈ ts, t ≤ k+L)
    {r : ℝ} (hr : r<1) (ret : Returns C 0 (k+L) r) :
    ∑ t ∈ ts, (Fintype.card α:ℝ)/(scale k w t:ℝ)^2 * count (event C name u t) ≤
      count (fun τ => pre τ #u=u) *
        ((#(centers name marks u):ℝ)*(cap (Fintype.card α) #u L 2 0/(1-r)) +
         ∑ q ∈ plain C name marks u, cap (Fintype.card α) #u L 2 (min 4 #(q\u)-1)/(1-r)) := by
  let A := centers name marks u
  let E := plain C name marks u
  let wgt (t : ℕ) := (Fintype.card α:ℝ)/(scale k w t:ℝ)^2
  let star (y : α) := included C u (starSet name u y)
  let edge (q : Finset α) := included C u (edgeSet name u q)
  let marked (t : ℕ) (τ : Ordering α) := ∃ y ∈ A, star y t τ
  have one (t : ℕ) :
      count (event C name u t) ≤ (∑ y ∈ A, count (star y t)) + ∑ q ∈ E, count (edge q t) := by
    have h := StoppedEndpointCover.count_le_sum E (event C name u t) (marked t) (fun q => edge q t) (by
      intro τ h
      obtain ⟨visit,live,has,q,hq,sub⟩ := h
      rcases cover C name marks u q (pre τ t) hq sub has with ⟨y,hy,inc⟩|⟨ok,inc⟩
      · exact Or.inl ⟨y,hy,visit,inc,live⟩
      · exact Or.inr ⟨q,ok,visit,inc,live⟩)
    have starCover := StoppedEndpointCover.count_le_sum A (marked t) (fun _ => False)
      (fun y => star y t) (fun τ h => Or.inr h)
    rw [show count (fun _ : Ordering α => False)=0 by simp [count],zero_add] at starCover
    linarith
  have bound := sum_le_sum (s := ts) (fun t _ => mul_le_mul_of_nonneg_left (one t)
    (show 0≤wgt t by unfold wgt; positivity))
  simp only [mul_add,mul_sum,sum_add_distrib] at bound
  rw [sum_comm (s := ts) (t := A),sum_comm (s := ts) (t := E)] at bound
  apply bound.trans
  rw [mul_add,mul_sum]
  apply add_le_add
  · calc
      _ ≤ ∑ _y ∈ A, count (fun τ => pre τ #u=u)*(cap (Fintype.card α) #u L 2 0/(1-r)) := by
        apply sum_le_sum
        intro y hy
        exact atom C ((subset_insert y u).trans (subset_insert ..)) (star_size name marks u hx hy)
          klo hw hl hg ts ht hr ret
      _ = _ := by simp [A,nsmul_eq_mul]; ring
  · apply sum_le_sum
    intro q hq
    exact atom C (subset_union_left.trans (subset_insert ..)) (edge_size C name (mem_filter.mp hq).1)
      klo hw hl hg ts ht hr ret

end CleanupPrice
