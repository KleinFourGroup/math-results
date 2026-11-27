import ClosureSystems.ChangingWitnesses

/-!
# Controlling the full multiplicity at a changing-label pivot

Three times the indicator of at least two labels, plus m times the indicator of
at least four, dominates |W|·1_{|W|≥2}. For each indicator we pay one first
pivot over the whole chain. At four labels the factor m is harmless on the
square-root band. This avoids treating each cardinality or dyad separately.
-/
open Finset ChainModel StoppedDyadCharge ChangingWitnesses
open scoped Classical
namespace WitnessVarianceTail
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Explicit finite geometry for the dyadic endpoint charges. q is a uniform
lower bound on each of the first four unused-position denominator factors. -/
structure Band (α : Type*) [Fintype α] where
  pivots : Finset ℕ
  ts : Finset ℕ
  b : ℕ → ℕ
  z : ℕ → ℕ
  H : ℕ
  L : ℕ
  q : ℕ
  qpos : 0 < q
  room : H + 16 ≤ Fintype.card α
  denom : ∀ a ∈ pivots, a + 4 + q ≤ Fintype.card α
  half : ∀ a ∈ pivots, 2*(H-a) ≤ Fintype.card α-a
  times : ∀ t ∈ ts, t ≤ H ∧ b t ∈ pivots ∧ b t + 16 ≤ t
  scales : ∀ a ∈ pivots, ∀ t ∈ Icc (a+1) H, 0 < z t ∧ t-a ≤ 2*z t ∧ z t ≤ L

noncomputable def priceBound (B : Band α) (r : ℝ) (F e d : ℕ) : ℝ :=
  (2:ℝ)^e * (Fintype.card α : ℝ) * (2*(B.L:ℝ))^d / (B.q:ℝ)^(e+d) / (1-r) +
    (Fintype.card α : ℝ) * ((e+d)*F : ℕ) / ((Fintype.card α-B.H).choose 16 : ℝ)

omit [DecidableEq α] in
lemma cap_bound (B : Band α) {a e d : ℕ} (ha : a ∈ B.pivots) (hj : e+d ≤ 4) :
    cap (Fintype.card α) a B.L e d ≤
    (2:ℝ)^e * (Fintype.card α : ℝ) * (2*(B.L:ℝ))^d / (B.q:ℝ)^(e+d) := by
  have h := B.denom a ha
  have hle : B.q^(e+d) ≤ (Fintype.card α-a).descFactorial (e+d) :=
    (Nat.pow_le_pow_left (by omega : B.q ≤ Fintype.card α-a+1-(e+d)) _).trans
      (Nat.pow_sub_le_descFactorial _ _)
  unfold cap
  apply div_le_div_of_nonneg_left (by positivity)
  · exact pow_pos (by exact_mod_cast B.qpos) _
  · exact_mod_cast hle

theorem indicators (C : Family α) (lab : Finset α → Option α) (B : Band α)
    (G : Path α → Prop) [DecidablePred G] (hG : ∀ a ∈ B.pivots, Past G a)
    {e d F : ℕ} (hj0 : 1 ≤ e+d) (hj : e+d ≤ 4) {r : ℝ} (hr : r < 1)
    (hret : ∀ a ∈ B.pivots, Returns C (a+(e+d)) B.H r)
    (hF : ∀ p ∈ C, #(PoolChain.midExc C lab p) ≤ F) :
    ∑ t ∈ B.ts, (Fintype.card α : ℝ) / (B.z t : ℝ)^e * count (Wanted C lab (e+d) G B.b t) ≤
      count (fun τ => G (pre τ)) * priceBound B r F e d := by
  have hm : B.H ≤ Fintype.card α := by have := B.room; omega
  have hd : 0 < ((Fintype.card α-B.H).choose 16 : ℝ) := by
    exact_mod_cast Nat.choose_pos (by have := B.room; omega)
  unfold priceBound
  apply ChangingWitnesses.price C lab B.pivots B.ts rfl B.b B.z G hG hm
    (fun t h => ⟨(B.times t h).1,(B.times t h).2.1⟩) (fun t h => by have := (B.times t h).2.2; omega)
    (fun a ha t ht => B.scales a ha t (mem_Icc.mpr ⟨by have := (mem_Icc.mp ht).1; omega,
      (mem_Icc.mp ht).2⟩)) hr _ hd hret (fun a ha =>
      div_le_div_of_nonneg_right (cap_bound B ha hj) (by linarith)) (Nat.cast_nonneg _) _ _ hF
  · positivity
  · intro t ht
    obtain ⟨hH,hp,hb⟩ := B.times t ht
    have hzp := (B.scales (B.b t) hp t (mem_Icc.mpr ⟨by omega,hH⟩)).1
    apply div_le_self (Nat.cast_nonneg _)
    exact one_le_pow₀ (by exact_mod_cast (show 1 ≤ B.z t by omega))
  · intro a ha t ht hab
    obtain ⟨hH,_,hb⟩ := B.times t ht
    exact_mod_cast StoppedExceptions.choose_tail (l := 16) (by omega : a+16 ≤ t) hH (B.half a ha)

noncomputable def multiMass (C : Family α) (lab : Finset α → Option α)
    (G : Path α → Prop) [DecidablePred G] (b t : ℕ) : ℝ :=
  ∑ τ : Ordering α, if G (pre τ) ∧ pre τ t ∈ C then PivotPool.g C lab (pre τ b) else 0

theorem multi (C : Family α) (lab : Finset α → Option α) (B : Band α)
    (G : Path α → Prop) [DecidablePred G] (hG : ∀ a ∈ B.pivots, Past G a)
    {F : ℕ} {r : ℝ} (hr : r < 1)
    (hret : ∀ a ∈ B.pivots, ∀ q ∈ C, a+1 ≤ #q → #q ≤ B.H →
      count (fun τ => pre τ #q = q ∧ ∃ i ∈ Ioc #q B.H, pre τ i ∈ C) ≤
        r*count (fun τ => pre τ #q = q))
    (hF : ∀ p ∈ C, #(PoolChain.midExc C lab p) ≤ F) :
    ∑ t ∈ B.ts, (Fintype.card α : ℝ) / (B.z t : ℝ)^2 * multiMass C lab G (B.b t) t ≤
      count (fun τ => G (pre τ)) * (3*priceBound B r F 2 0 +
        (Fintype.card α : ℝ)*priceBound B r F 2 2) := by
  have hret' (j : ℕ) (hj : 1 ≤ j) (a : ℕ) (ha : a ∈ B.pivots) : Returns C (a+j) B.H r := by
    intro q hq hsize hH
    exact hret a ha q hq (by omega) hH
  have h2 := indicators C lab B G hG (e := 2) (d := 0) (by decide) (by decide) hr
    (hret' _ (by decide)) hF
  have h4 := indicators C lab B G hG (e := 2) (d := 2) (by decide) (by decide) hr
    (hret' _ (by decide)) hF
  have each (t : ℕ) : multiMass C lab G (B.b t) t ≤ 3 * count (Wanted C lab 2 G B.b t) +
      (Fintype.card α : ℝ) * count (Wanted C lab 4 G B.b t) := by
    simp only [multiMass, count, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro τ _
    have hcard := card_le_univ (PivotPool.W C lab (pre τ (B.b t)))
    by_cases good : G (pre τ) ∧ pre τ t ∈ C
    · simp only [good, ↓reduceIte, Wanted, true_and, PivotPool.g]
      split_ifs <;> norm_cast <;> omega
    · simp [good, Wanted, ← and_assoc]
  let w (t : ℕ) := (Fintype.card α : ℝ) / (B.z t : ℝ)^2
  calc
    _ ≤ ∑ t ∈ B.ts, w t * (3*count (Wanted C lab 2 G B.b t) +
        (Fintype.card α : ℝ)*count (Wanted C lab 4 G B.b t)) :=
      sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left (each t) (by unfold w; positivity))
    _ = 3*(∑ t ∈ B.ts, w t * count (Wanted C lab 2 G B.b t)) +
        (Fintype.card α : ℝ)*(∑ t ∈ B.ts, w t * count (Wanted C lab 4 G B.b t)) := by
      simp only [mul_add, sum_add_distrib, mul_sum]
      congr 1 <;> apply sum_congr rfl <;> intros <;> ring
    _ ≤ _ := by
      dsimp [w]
      nlinarith [mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) (Fintype.card α))]

end WitnessVarianceTail
