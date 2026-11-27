import ClosureSystems.StoppedDyadCharge

/-!
# Moving an already acquired witness to the first free position

Fix the prefix u at size a and a point x outside it. At a later pivot b>a,
condition on x already having appeared. The probability of any event that can
see the pivot and the future then agrees exactly with its probability from
the extended start u∪{x} at a+1. The event has the prefactor (b-a)/(m-a).
The lifted start is the same for every b, allowing a subsequent stopping rule.
-/

open Finset ChainModel StoppedDyadCharge
open scoped Classical Nat
namespace AcquiredPointLift

variable {α : Type*} [Fintype α] [DecidableEq α]

def Future (Q : Path α → Prop) (b : ℕ) : Prop :=
  ∀ f g : Path α, (∀ i, b ≤ i → f i = g i) → (Q f ↔ Q g)

lemma count_congr (P Q : Ordering α → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ τ, P τ ↔ Q τ) : count P = count Q := by
  unfold count
  rw [filter_congr (fun τ _ => h τ)]

lemma sum_sites (V : Finset (Finset α)) (b : ℕ) (P : Ordering α → Prop) [DecidablePred P]
    (h : ∀ τ, P τ → pre τ b ∈ V) :
    count P = ∑ v ∈ V, count (fun τ => pre τ b = v ∧ P τ) := by
  have hmap : ∀ τ ∈ univ.filter P, pre τ b ∈ V := fun τ hτ => h τ (mem_filter.mp hτ).2
  have hn := card_eq_sum_card_fiberwise hmap
  unfold count
  rw [hn, Nat.cast_sum]
  apply sum_congr rfl
  intro v hv
  rw [filter_filter]
  congr 1
  exact congrArg card (filter_congr (fun _ _ => and_comm))

lemma site_positive {b : ℕ} {v : Finset α} (hv : #v = b) :
    0 < count (fun τ => pre τ b = v) := by
  unfold count
  rw [level_count hv]
  positivity

lemma history_factor {b : ℕ} {v : Finset α} (hv : #v = b)
    (P Q : Path α → Prop) [DecidablePred P] [DecidablePred Q] (hP : Past P b) (hQ : Future Q b) :
    count (fun τ => pre τ b = v ∧ P (pre τ) ∧ Q (pre τ)) =
      count (fun τ => pre τ b = v ∧ P (pre τ)) *
      (count (fun τ => pre τ b = v ∧ Q (pre τ)) / count (fun τ => pre τ b = v)) := by
  rw [← mul_div_assoc, eq_div_iff (site_positive hv).ne']
  unfold count
  exact_mod_cast markov P Q hP hQ (v := v)

/-- On each possible pivot containing u and x the orderings from the two
starts are in the same ratio. This identity is independent of the pivot. -/
lemma pair_ratio {u v : Finset α} {a b : ℕ} {x : α}
    (hu : #u = a) (hv : #v = b) (hx : x ∉ u) (huv : insert x u ⊆ v) (hab : a < b) :
    ((a+1 : ℕ) : ℝ) * count (fun τ => pre τ b = v ∧ pre τ a = u) =
    ((b-a : ℕ) : ℝ) * count (fun τ => pre τ b = v ∧ pre τ (a+1) = insert x u) := by
  rw [count_congr _ (fun τ => pre τ a = u ∧ pre τ b = v) (fun _ => and_comm),
      count_congr (fun τ => pre τ b = v ∧ pre τ (a+1) = insert x u)
        (fun τ => pre τ (a+1) = insert x u ∧ pre τ b = v) (fun _ => and_comm)]
  unfold count
  have hs : #(insert x u) = a+1 := by rw [card_insert_of_notMem hx, hu]
  rw [pair_count ((subset_insert x u).trans huv) hu hv, pair_count huv hs hv]
  have hfac : (b-a)! = (b-a) * (b-(a+1))! := by
    conv_lhs => rw [show b-a = (b-(a+1))+1 by omega, Nat.factorial_succ]
    congr 1; omega
  rw [Nat.factorial_succ a, hfac]
  push_cast
  ring

/-- Unnormalized insertion count for an arbitrary pivot-and-future event. -/
theorem insertion_count {u : Finset α} {a b : ℕ} {x : α} (hu : #u = a) (hx : x ∉ u)
    (hab : a < b) (hb : b ≤ Fintype.card α) (Q : Path α → Prop) [DecidablePred Q] (hQ : Future Q b) :
    ((a+1 : ℕ) : ℝ) * count (fun τ => pre τ a = u ∧ x ∈ pre τ b ∧ Q (pre τ)) =
      ((b-a : ℕ) : ℝ) * count (fun τ => pre τ (a+1) = insert x u ∧ Q (pre τ)) := by
  let V := (powersetCard b (univ : Finset α)).filter (fun v => insert x u ⊆ v)
  have hV (τ : Ordering α) : pre τ b ∈ V ↔ insert x u ⊆ pre τ b := by
    simp [V, card_pre τ hb]
  rw [sum_sites V b (fun τ => pre τ a = u ∧ x ∈ pre τ b ∧ Q (pre τ)) (fun τ h => (hV τ).mpr (insert_subset h.2.1
      (h.1 ▸ PoolChain.pre_mono τ hab.le))),
    sum_sites V b (fun τ => pre τ (a+1) = insert x u ∧ Q (pre τ)) (fun τ h =>
      (hV τ).mpr (h.1 ▸ PoolChain.pre_mono τ (by omega))), mul_sum, mul_sum]
  apply sum_congr rfl
  intro v hv
  obtain ⟨hvb, huv⟩ := mem_filter.mp hv
  have hvsize : #v = b := (mem_powersetCard.mp hvb).2
  have hxv := huv (mem_insert_self x u)
  rw [count_congr _ (fun τ => pre τ b = v ∧ pre τ a = u ∧ Q (pre τ)) (fun τ => by
        constructor
        · exact fun h => ⟨h.1, h.2.1, h.2.2.2⟩
        · exact fun h => ⟨h.1, h.2.1, h.1 ▸ hxv, h.2.2⟩),
      history_factor hvsize (fun f => f a = u) Q (fun f g e => by dsimp; rw [e a hab.le]) hQ,
      history_factor hvsize (fun f => f (a+1) = insert x u) Q
        (fun f g e => by dsimp; rw [e (a+1) (by omega)]) hQ,
      ← mul_assoc, pair_ratio hu hvsize hx huv hab, mul_assoc]

theorem insertion_law {u : Finset α} {a b : ℕ} {x : α} (hu : #u = a) (hx : x ∉ u)
    (hab : a < b) (hb : b ≤ Fintype.card α) (Q : Path α → Prop) [DecidablePred Q] (hQ : Future Q b) :
    count (fun τ => pre τ a = u ∧ x ∈ pre τ b ∧ Q (pre τ)) /
        count (fun τ => pre τ a = u) =
      ((b-a : ℕ) : ℝ) / ((Fintype.card α-a : ℕ) : ℝ) *
        (count (fun τ => pre τ (a+1) = insert x u ∧ Q (pre τ)) /
          count (fun τ => pre τ (a+1) = insert x u)) := by
  have hs : #(insert x u) = a+1 := by rw [card_insert_of_notMem hx, hu]
  have hbase : ((Fintype.card α-a : ℕ) : ℝ) * count (fun τ => pre τ (a+1) = insert x u) =
      ((a+1 : ℕ) : ℝ) * count (fun τ => pre τ a = u) := by
    unfold count
    rw [level_count hu, level_count hs, Nat.factorial_succ a]
    have hfac : (Fintype.card α - a)! = (Fintype.card α-a) * (Fintype.card α-(a+1))! := by
      conv_lhs => rw [show Fintype.card α-a = (Fintype.card α-(a+1))+1 by omega, Nat.factorial_succ]
      congr 1; omega
    rw [hfac]
    push_cast
    ring
  have heq := insertion_count hu hx hab hb Q hQ
  have hm : (0:ℝ) < ((Fintype.card α-a : ℕ) : ℝ) := by exact_mod_cast (show 0 < Fintype.card α-a by omega)
  rw [div_mul_div_comm, div_eq_div_iff (site_positive hu).ne'
    (mul_pos hm (site_positive hs)).ne', hbase]
  linear_combination count (fun τ => pre τ a = u) * heq

end AcquiredPointLift

