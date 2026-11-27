import ClosureSystems.StoppedEndpointCover

/-!
# Exceptional endpoint lists at a stopping pivot

Given a fixed pivot and any event of its past, count its future visits to a
finite list E on distant heights. Every q on the list can only be visited
at its own rank. No factor equal to the number of heights or cuts is needed.
-/
open Finset ChainModel StoppedDyadCharge AcquiredPointLift
open scoped Classical
namespace StoppedExceptions
variable {α : Type*} [Fintype α] [DecidableEq α]

lemma endpoint (P : Path α → Prop) [DecidablePred P] {u q : Finset α} {a t : ℕ}
    (hu : #u = a) (hq : #q = t) (ha : a ≤ t) (hp : Past P a) {D : ℝ}
    (hD : 0 < D) (hc : D ≤ ((Fintype.card α-a).choose (t-a) : ℝ)) :
    count (fun τ => pre τ a = u ∧ P (pre τ) ∧ pre τ t = q) ≤
      count (fun τ => pre τ a = u ∧ P (pre τ)) / D := by
  rw [history_factor hu P (fun f => f t = q) hp
    (fun f g hg => by dsimp; rw [hg t ha])]
  conv_rhs => rw [div_eq_mul_one_div]
  apply mul_le_mul_of_nonneg_left _ (by unfold count; positivity)
  by_cases hsub : u ⊆ q
  · have heq := transition hsub hu hq
    have hden := site_positive hu
    rw [div_le_div_iff₀ hden hD, one_mul]
    have hm : count (fun τ => pre τ a = u ∧ pre τ t = q) *
        ((Fintype.card α-a).choose (t-a) : ℝ) = count (fun τ => pre τ a = u) := by
      unfold count
      exact_mod_cast heq
    exact (mul_le_mul_of_nonneg_left hc (by unfold count; positivity)).trans hm.le
  · have empty : count (fun τ => pre τ a = u ∧ pre τ t = q) = 0 := by
      have h (τ : Ordering α) : ¬(pre τ a = u ∧ pre τ t = q) := by
        rintro ⟨hu', hq'⟩
        exact hsub (hu' ▸ hq' ▸ PoolChain.pre_mono τ ha)
      simp [count, h]
    simp [empty, hD.le]

theorem list_bound (E : Finset (Finset α)) (P : Path α → Prop) [DecidablePred P]
    {u : Finset α} {a : ℕ} (hu : #u = a) (hp : Past P a) (ts : Finset ℕ)
    (hts : ∀ t ∈ ts, a ≤ t ∧ t ≤ Fintype.card α) {D : ℝ} (hD : 0 < D)
    (hc : ∀ t ∈ ts, D ≤ ((Fintype.card α-a).choose (t-a) : ℝ)) :
    ∑ t ∈ ts, count (fun τ => pre τ a = u ∧ P (pre τ) ∧ pre τ t ∈ E) ≤
      (#E : ℝ) * (count (fun τ => pre τ a = u ∧ P (pre τ)) / D) := by
  let M := count (fun τ => pre τ a = u ∧ P (pre τ)) / D
  have hM : 0 ≤ M := by unfold M count; positivity
  have each (t : ℕ) (ht : t ∈ ts) :
      count (fun τ => pre τ a = u ∧ P (pre τ) ∧ pre τ t ∈ E) ≤
        ∑ q ∈ E, (if #q = t then M else 0) := by
    let R := E.filter (fun q => #q = t)
    rw [sum_sites R t (fun τ => pre τ a = u ∧ P (pre τ) ∧ pre τ t ∈ E)
      (fun τ h => mem_filter.mpr ⟨h.2.2, card_pre τ (hts t ht).2⟩), ← sum_filter]
    apply sum_le_sum
    intro q hq
    obtain ⟨hqE, heq⟩ := mem_filter.mp hq
    rw [count_congr _ (fun τ => pre τ a = u ∧ P (pre τ) ∧ pre τ t = q) (fun τ => by
      constructor
      · exact fun h => ⟨h.2.1, h.2.2.1, h.1⟩
      · exact fun h => ⟨h.2.2,h.1,h.2.1,h.2.2 ▸ hqE⟩)]
    exact endpoint P hu heq (hts t ht).1 hp hD (hc t ht)
  have hsum := sum_le_sum (s := ts) each
  rw [sum_comm] at hsum
  calc
    _ ≤ _ := hsum
    _ ≤ ∑ _q ∈ E, M := by
      apply sum_le_sum
      intro q _
      by_cases h : #q ∈ ts <;> simp [eq_comm (a := #q), h, hM]
    _ = _ := by simp [M, nsmul_eq_mul]

theorem choose_tail {m a H l t : ℕ} (ha : a+l ≤ t) (ht : t ≤ H)
    (hh : 2*(H-a) ≤ m-a) :
    (m-H).choose l ≤ (m-a).choose (t-a) := by
  have h1 : (m-H).choose l ≤ (m-a).choose l := Nat.choose_le_choose l (by omega)
  apply h1.trans
  have hstep {j : ℕ} (hj : j < t-a) : (m-a).choose j ≤ (m-a).choose (j+1) :=
    Nat.choose_le_succ_of_lt_half_left (by omega)
  have climb (j : ℕ) (hl : l ≤ j) (hj : j ≤ t-a) : (m-a).choose l ≤ (m-a).choose j := by
    induction j with
    | zero =>
      have e : l = 0 := by omega
      rw [e]
    | succ j ih =>
      rcases eq_or_lt_of_le hl with eq | lt
      · rw [eq]
      · exact (ih (by omega) (by omega)).trans (hstep (by omega))
  exact climb _ (by omega) le_rfl

def Bad (I : Finset (ℕ × Finset α)) (E : ℕ × Finset α → Finset (Finset α))
    (G : Path α → Prop) (b : ℕ → ℕ) (t : ℕ) (τ : Ordering α) : Prop :=
  ∃ i ∈ I, i.1 ≤ b t ∧ pre τ i.1 = i.2 ∧ (G (pre τ) ∧ noEarlier I i.1 (pre τ)) ∧
    pre τ t ∈ E i

/-- Running all exceptional lists after their respective first visits costs only
one list budget, even under an initial event G such as a lifted start. -/
theorem first_list (I : Finset (ℕ × Finset α)) (E : ℕ × Finset α → Finset (Finset α))
    (G : Path α → Prop) [DecidablePred G] (hG : ∀ i ∈ I, Past G i.1)
    (b : ℕ → ℕ) (ts : Finset ℕ) (w : ℕ → ℝ) {D F Wmax : ℝ}
    (hD : 0 < D) (hF : 0 ≤ F) (hmax : 0 ≤ Wmax)
    (hw : ∀ t ∈ ts, 0 ≤ w t ∧ w t ≤ Wmax)
    (hu : ∀ i ∈ I, #i.2 = i.1) (hE : ∀ i ∈ I, (#(E i) : ℝ) ≤ F)
    (ht : ∀ i ∈ I, ∀ t ∈ ts, i.1 ≤ b t →
      i.1 ≤ t ∧ t ≤ Fintype.card α ∧ D ≤ ((Fintype.card α-i.1).choose (t-i.1) : ℝ)) :
    ∑ t ∈ ts, w t * count (Bad I E G b t) ≤
      count (fun τ => G (pre τ)) * (Wmax * F / D) := by
  let A (i : ℕ × Finset α) (t : ℕ) (τ : Ordering α) :=
    pre τ i.1 = i.2 ∧ (G (pre τ) ∧ noEarlier I i.1 (pre τ)) ∧ pre τ t ∈ E i
  let stop (i : ℕ × Finset α) := count (fun τ => pre τ i.1 = i.2 ∧ G (pre τ) ∧ noEarlier I i.1 (pre τ))
  have key (t : ℕ) : count (Bad I E G b t) ≤
      ∑ i ∈ I, (if i.1 ≤ b t then count (A i t) else 0) := by
    have h0 := StoppedEndpointCover.count_le_sum I (Bad I E G b t) (fun _ => False)
      (fun i τ => i.1 ≤ b t ∧ A i t τ) (fun τ h => Or.inr h)
    have zero : count (fun _ : Ordering α => False) = 0 := by simp [count]
    rw [zero, zero_add] at h0
    refine h0.trans_eq (sum_congr rfl ?_)
    intro i hi
    by_cases h : i.1 ≤ b t <;> simp [h, count]
  have each (i : ℕ × Finset α) (hi : i ∈ I) :
      ∑ t ∈ ts, w t * (if i.1 ≤ b t then count (A i t) else 0) ≤ stop i * (Wmax*F/D) := by
    let J := ts.filter (fun t => i.1 ≤ b t)
    have hjt (t : ℕ) (hj : t ∈ J) := ht i hi t (mem_filter.mp hj).1 (mem_filter.mp hj).2
    have hp : Past (fun f => G f ∧ noEarlier I i.1 f) i.1 :=
      fun f g e => and_congr (hG i hi f g e) (past_noEarlier I i.1 f g e)
    have hlist := list_bound (E i) (fun f => G f ∧ noEarlier I i.1 f) (hu i hi) hp J
      (fun t h => ⟨(hjt t h).1,(hjt t h).2.1⟩) hD (fun t h => (hjt t h).2.2)
    change (∑ t ∈ J, count (A i t)) ≤ #(E i) * (stop i/D) at hlist
    simp only [mul_ite, mul_zero, ← sum_filter]
    calc
      _ ≤ ∑ t ∈ J, Wmax * count (A i t) := sum_le_sum fun t h =>
        mul_le_mul_of_nonneg_right (hw t (mem_filter.mp h).1).2 (by unfold count; positivity)
      _ = _ := (mul_sum ..).symm
      _ ≤ Wmax * (#(E i) * (stop i/D)) := mul_le_mul_of_nonneg_left hlist hmax
      _ ≤ Wmax * (F * (stop i/D)) := by
        apply mul_le_mul_of_nonneg_left _ hmax
        exact mul_le_mul_of_nonneg_right (hE i hi) (by unfold stop count; positivity)
      _ = _ := by ring
  calc
    _ ≤ ∑ t ∈ ts, w t * ∑ i ∈ I, (if i.1 ≤ b t then count (A i t) else 0) :=
      sum_le_sum fun t h => mul_le_mul_of_nonneg_left (key t) (hw t h).1
    _ = _ := by simp only [mul_sum]; exact sum_comm
    _ ≤ ∑ i ∈ I, stop i * (Wmax*F/D) := sum_le_sum each
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (first_mass I G) (by positivity)

end StoppedExceptions
