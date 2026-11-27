import ClosureSystems.PoolEntropyRanks
import ClosureSystems.OrderedWindowEntropy

/-! Partition a full pool by its ranks in the same order used for all
distant witnesses. Finite sums allow the two boundary ranks to be empty. -/
open Finset FarStarEntropy OrderedWindowEntropy SplitEntropy ForcedFibres PoolEntropyRanks
open scoped Classical
namespace PoolRankEntropySum
variable {α A : Type} [Fintype α] [DecidableEq α] [Fintype A]

lemma uniqueSum {I : Type} [DecidableEq I] (R : Finset I) (f : I → ℕ)
    (inj : Function.Injective f) (t : ℕ) (a : ℝ) :
    (∑ r∈R, if t=f r then a else 0)=(if t∈R.image f then a else 0) := by
  classical
  by_cases mem : t∈R.image f
  · obtain ⟨r,hr,rfl⟩ := mem_image.mp mem; rw [if_pos (mem_image_of_mem _ hr)]
    rw [sum_eq_single_of_mem r hr]; simp
    intro b _ ne; exact if_neg (fun eq => ne (inj eq.symm))
  · rw [if_neg mem]; apply sum_eq_zero; intro r hr
    by_cases eq : t=f r
    · exact (mem (mem_image.mpr ⟨r,hr,eq.symm⟩)).elim
    · simp [eq]

lemma byRank (C : Family α) (R : Finset ℕ) (j : ℕ) (f : Site α → ℝ) :
    (∑ r∈R,∑ q∈level C (r+j),f q)=∑ q∈C,if #q∈R.image (fun r => r+j) then f q else 0 := by
  simp only [level,sum_filter]; rw [sum_comm]
  exact sum_congr rfl (fun q _ => uniqueSum R (fun r => r+j) (fun _ _ h => Nat.add_right_cancel h) _ _)
lemma fullRank (C : Family α) (R : Finset ℕ) (j : ℕ) (f : Site α → ℝ)
    (allq : ∀ q∈C,#q∈R.image (fun r => r+j)) :
    (∑ r∈R,∑ q∈level C (r+j),f q)=∑ q∈C,f q := by
  rw [byRank]; exact sum_congr rfl (fun q hq => if_pos (allq q hq))
lemma subRank (C : Family α) (R : Finset ℕ) (j : ℕ) (f : Site α → ℝ) (pos : ∀ q∈C,0≤f q) :
    (∑ r∈R,∑ q∈level C (r+j),f q)≤∑ q∈C,f q := by
  rw [byRank]; exact sum_le_sum (fun q hq => by split <;> simp [pos q hq])
lemma cards (C : Family α) (R : Finset ℕ) (j : ℕ) :
    (∑ r∈R,(#(level C (r+j)):ℝ))≤#C := by
  simpa using subRank C R j (fun _ => 1) (by simp)

lemma congr_order (x : Site α → A → Bool) (f g : Site α → ℝ) (is : List (Site α))
    (m : A → ℝ) (eq : ∀ i∈is,f i=g i) : ordered x f is m=ordered x g is m := by
  induction is generalizing m with
  | nil => rfl
  | cons i is ih =>
    have tail (q) (h : q∈is) := eq q (List.mem_cons_of_mem _ h)
    simp only [ordered,eq i (by simp),ih _ tail]

theorem cover (C : Family α) (R : Finset ℕ) (j : ℕ) (b : Site α → ℝ) (pos : ∀ q∈C,0≤b q)
    (allq : ∀ q∈C,#q∈R.image (fun r => r+j)) (x : Site α → A → Bool)
    (is : List (Site α)) (full : is.toFinset=C) (m : A → ℝ) (hm : ∀ a,0 ≤ m a) :
    ordered x b is m ≤ ∑ r∈R,ordered x b (is.filter (fun q => decide (q∈level C (r+j)))) m := by
  let b0 := fun q => if q∈C then b q else 0
  have h (q : Site α) : (∑ r∈R, if decide (q∈level C (r+j)) then b0 q else 0)=1*b0 q := by
    by_cases mem : q∈C
    · simpa [level,mem,allq q mem] using uniqueSum R (fun r => r+j) (fun _ _ h => Nat.add_right_cancel h) (#q) (b0 q)
    · simp [level,mem,b0]
  have hh := OrderedWindowEntropy.cover R (fun r q => decide (q∈level C (r+j))) (fun _ => b0)
    (fun _ q => by dsimp [b0]; split <;> simp_all) b0 1 h x is m hm
  have agree (q : Site α) (hq : q∈is) : b0 q=b q := if_pos (full ▸ List.mem_toFinset.mpr hq)
  rw [one_mul,congr_order x b0 b is m agree] at hh
  apply hh.trans_eq; apply sum_congr rfl; intro r _
  apply congr_order; intro q hq; exact agree q (List.mem_filter.mp hq).1

end PoolRankEntropySum
