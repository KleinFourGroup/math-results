import ClosureSystems.PoolChain

/-!
# A fixed set of required points chosen at a stopping site

On a uniform ordering, a past event at a specified pivot can select a finite
set S of required points. For any restart-bounded pool C, count the later live
endpoints that contain S. The sum uses all heights at once. With d+2 required
points the dyadic coefficient is at most 4m(2L)^d/(m-a)_(d+2)/(1-r).
For a family of disjoint stopped histories the same bound is multiplied by
their total mass. This allows the witnesses at later dyads to change.
-/

open Finset ChainModel
open scoped Classical
namespace StoppedDyadCharge

variable {α : Type*} [Fintype α] [DecidableEq α]
abbrev Ordering (α : Type*) [Fintype α] := α ≃ Fin (Fintype.card α)
abbrev Path (α : Type*) := ℕ → Finset α

noncomputable def count (P : Ordering α → Prop) [DecidablePred P] : ℝ :=
  ((univ.filter P).card : ℝ)

def Returns (C : Finset (Finset α)) (lo H : ℕ) (r : ℝ) : Prop :=
  ∀ q ∈ C, lo ≤ #q → #q ≤ H →
    count (fun τ => pre τ #q = q ∧ ∃ i ∈ Ioc #q H, pre τ i ∈ C) ≤
      r * count (fun τ => pre τ #q = q)

def Past (P : Path α → Prop) (a : ℕ) : Prop :=
  ∀ f g : Path α, (∀ i, i ≤ a → f i = g i) → (P f ↔ P g)

noncomputable def cap (m a L e d : ℕ) : ℝ :=
  (2 : ℝ)^e * (m : ℝ) * (2 * (L : ℝ)) ^ d / ((m - a).descFactorial (e + d) : ℝ)

theorem required_cap {m a L e d t z : ℕ} (hsize : a + (e + d) ≤ m)
    (hzpos : 0 < z) (hz : t - a ≤ 2 * z) (hzL : z ≤ L) :
    (m : ℝ) / (z : ℝ)^e * ((t-a).descFactorial (e+d) : ℝ) /
        ((m-a).descFactorial (e+d) : ℝ) ≤ cap m a L e d := by
  have hden : (0 : ℝ) < ((m - a).descFactorial (e+d) : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (by omega)
  have hfac : (t-a).descFactorial (e+d) ≤ (2*z)^e * (2*L)^d := calc
    _ ≤ (t-a)^(e+d) := Nat.descFactorial_le_pow _ _
    _ = (t-a)^e * (t-a)^d := pow_add _ _ _
    _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left hz _) (Nat.pow_le_pow_left (by omega) _)
  have hR : ((t-a).descFactorial (e+d) : ℝ) ≤ (2*(z:ℝ))^e * (2*(L:ℝ))^d := by
    exact_mod_cast hfac
  have hzr : (0:ℝ) < z := by exact_mod_cast hzpos
  rw [cap, div_le_div_iff_of_pos_right hden, div_mul_eq_mul_div,
    div_le_iff₀ (pow_pos hzr e)]
  rw [mul_pow] at hR
  nlinarith [mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg (α := ℝ) m)]

/-- Exact finite coefficient for cleanup with any number e+d of named points. -/
theorem all_heights (C : Finset (Finset α)) {a lo H L e d : ℕ} {u S : Finset α}
    (huS : u ⊆ S) (hu : #u = a) (hS : #S = a + (e+d))
    (hslo : a + (e+d) ≤ lo) (hH : H ≤ Fintype.card α)
    (z : ℕ → ℕ) (hz : ∀ t ∈ Icc lo H, 0 < z t ∧ t-a ≤ 2*z t ∧ z t ≤ L)
    {r : ℝ} (hr : r < 1) (hret : Returns C lo H r) :
    ∑ t ∈ Icc lo H, (Fintype.card α : ℝ) / (z t : ℝ)^e *
        (count (fun τ => pre τ a = u ∧ S ⊆ pre τ t ∧ pre τ t ∈ C) /
          count (fun τ => pre τ a = u)) ≤ cap (Fintype.card α) a L e d / (1-r) := by
  have hsize := hS ▸ card_le_univ S
  unfold count
  apply PoolChain.edge_charge C huS hu hS hslo hH (fun t => (Fintype.card α : ℝ) / (z t : ℝ)^e) (fun _ _ => by positivity)
    (show 0 ≤ cap (Fintype.card α) a L e d by unfold cap; positivity) hr _ hret
  intro t ht
  rw [Nat.add_sub_cancel_left]
  exact required_cap hsize (hz t ht).1 (hz t ht).2.1 (hz t ht).2.2

lemma stopped_factor {a t : ℕ} {u S : Finset α} (hu : #u = a) (hat : a ≤ t)
    (P : Path α → Prop) [DecidablePred P] (hp : Past P a) (C : Finset (Finset α)) :
    count (fun τ => pre τ a = u ∧ P (pre τ) ∧ S ⊆ pre τ t ∧ pre τ t ∈ C) =
      count (fun τ => pre τ a = u ∧ P (pre τ)) *
        (count (fun τ => pre τ a = u ∧ S ⊆ pre τ t ∧ pre τ t ∈ C) /
          count (fun τ => pre τ a = u)) := by
  have hpos : 0 < count (fun τ => pre τ a = u) := by
    unfold count
    rw [level_count hu]
    positivity
  have hm := markov (a := a) (v := u) P (fun f => S ⊆ f t ∧ f t ∈ C) hp
    (fun f g hg => by rw [hg t hat])
  rw [← mul_div_assoc, eq_div_iff hpos.ne']
  unfold count
  exact_mod_cast hm

/-- Selecting the witness set at a stopping pivot costs only the mass of that stop.
The defining predicate may depend on the whole pre-pivot history. -/
theorem stopped_charge (C : Finset (Finset α)) {a lo H L e d : ℕ} {u S : Finset α}
    (huS : u ⊆ S) (hu : #u = a) (hS : #S = a + (e+d))
    (hslo : a + (e+d) ≤ lo) (hH : H ≤ Fintype.card α)
    (P : Path α → Prop) [DecidablePred P] (hp : Past P a) (z : ℕ → ℕ)
    (hz : ∀ t ∈ Icc lo H, 0 < z t ∧ t-a ≤ 2*z t ∧ z t ≤ L)
    {r : ℝ} (hr : r < 1) (hret : Returns C lo H r) :
    ∑ t ∈ Icc lo H, (Fintype.card α : ℝ) / (z t : ℝ)^e *
        count (fun τ => pre τ a = u ∧ P (pre τ) ∧ S ⊆ pre τ t ∧ pre τ t ∈ C) ≤
      count (fun τ => pre τ a = u ∧ P (pre τ)) * (cap (Fintype.card α) a L e d / (1-r)) := by
  have heq := fun t (ht : t ∈ Icc lo H) => stopped_factor (S := S) hu
    (show a ≤ t by have := (mem_Icc.mp ht).1; omega) P hp C
  calc
    _ = count (fun τ => pre τ a = u ∧ P (pre τ)) *
        ∑ t ∈ Icc lo H, (Fintype.card α : ℝ) / (z t : ℝ)^e *
          (count (fun τ => pre τ a = u ∧ S ⊆ pre τ t ∧ pre τ t ∈ C) /
            count (fun τ => pre τ a = u)) := by
        rw [mul_sum]
        exact sum_congr rfl (fun t ht => by rw [heq t ht]; ring)
    _ ≤ _ := mul_le_mul_of_nonneg_left (all_heights C huS hu hS hslo hH z hz hr hret)
      (by unfold count; positivity)

/-- Being the first eligible site strictly before the future depends only on the
prefix through one's own height. The site itself is fixed separately. -/
def noEarlier (I : Finset (ℕ × Finset α)) (a : ℕ) (f : Path α) : Prop :=
  ∀ i ∈ I, i.1 < a → f i.1 ≠ i.2

omit [Fintype α] [DecidableEq α] in
lemma past_noEarlier (I : Finset (ℕ × Finset α)) (a : ℕ) : Past (noEarlier I a) a := by
  intro f g h
  unfold noEarlier
  constructor <;> intro hp i hi hia
  · rw [← h i.1 hia.le]; exact hp i hi hia
  · rw [h i.1 hia.le]; exact hp i hi hia

theorem first_mass (I : Finset (ℕ × Finset α)) (G : Path α → Prop) [DecidablePred G] :
    ∑ i ∈ I, count (fun τ => pre τ i.1 = i.2 ∧ G (pre τ) ∧ noEarlier I i.1 (pre τ)) ≤
      count (fun τ => G (pre τ)) := by
  have hcard (τ : Ordering α) : #(I.filter fun i =>
      pre τ i.1 = i.2 ∧ G (pre τ) ∧ noEarlier I i.1 (pre τ)) ≤
        (if G (pre τ) then 1 else 0) := by
    by_cases hg : G (pre τ)
    swap
    · simp [hg]
    simp only [hg, ↓reduceIte]
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi, hit, _, hfirst⟩ := mem_filter.mp hi
    obtain ⟨hj, hjt, _, hjfirst⟩ := mem_filter.mp hj
    rcases lt_trichotomy i.1 j.1 with lt | eq | gt
    · exact (hjfirst i hi lt hit).elim
    · exact Prod.ext eq (hit.symm.trans ((congrArg (pre τ) eq).trans hjt))
    · exact (hfirst j hj gt hjt).elim
  unfold count
  have hn : (∑ i ∈ I, #(univ.filter fun τ : Ordering α =>
      pre τ i.1 = i.2 ∧ G (pre τ) ∧ noEarlier I i.1 (pre τ))) ≤
        #(univ.filter fun τ : Ordering α => G (pre τ)) := by
    simp only [card_filter]
    rw [sum_comm]
    apply sum_le_sum
    intro τ _
    simpa only [card_filter] using hcard τ
  exact_mod_cast hn

/-- The mass bound applies to one first pivot across *all* tested sites and all
dyads, even when the chosen required set varies from site to site. -/
theorem first_pivot_charge (C : Finset (Finset α)) (I : Finset (ℕ × Finset α))
    (S : ℕ × Finset α → Finset α) (lo : ℕ × Finset α → ℕ) {H L e d : ℕ}
    (G : Path α → Prop) [DecidablePred G] (hG : ∀ i ∈ I, Past G i.1)
    (hsub : ∀ i ∈ I, i.2 ⊆ S i) (hsite : ∀ i ∈ I, #i.2 = i.1)
    (hsize : ∀ i ∈ I, #(S i) = i.1 + (e+d))
    (hlo : ∀ i ∈ I, i.1 + (e+d) ≤ lo i) (hH : H ≤ Fintype.card α)
    (z : ℕ → ℕ) (hz : ∀ i ∈ I, ∀ t ∈ Icc (lo i) H, 0 < z t ∧ t-i.1 ≤ 2*z t ∧ z t ≤ L)
    {r M : ℝ} (hr : r < 1) (hret : ∀ i ∈ I, Returns C (lo i) H r)
    (hM : 0 ≤ M) (hcap : ∀ i ∈ I, cap (Fintype.card α) i.1 L e d / (1-r) ≤ M) :
    ∑ i ∈ I, ∑ t ∈ Icc (lo i) H, (Fintype.card α : ℝ) / (z t : ℝ)^e *
      count (fun τ => pre τ i.1 = i.2 ∧ (G (pre τ) ∧ noEarlier I i.1 (pre τ)) ∧
        S i ⊆ pre τ t ∧ pre τ t ∈ C) ≤ count (fun τ => G (pre τ)) * M := by
  calc
    _ ≤ ∑ i ∈ I, count (fun τ => pre τ i.1 = i.2 ∧ G (pre τ) ∧ noEarlier I i.1 (pre τ)) * M := by
      apply sum_le_sum
      intro i hi
      have hp : Past (fun f => G f ∧ noEarlier I i.1 f) i.1 :=
        fun f g e => and_congr (hG i hi f g e) (past_noEarlier I i.1 f g e)
      exact (stopped_charge C (hsub i hi) (hsite i hi) (hsize i hi) (hlo i hi) hH
        _ hp z (hz i hi) hr (hret i hi)).trans
        (mul_le_mul_of_nonneg_left (hcap i hi) (by unfold count; positivity))
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (first_mass I G) hM

end StoppedDyadCharge

