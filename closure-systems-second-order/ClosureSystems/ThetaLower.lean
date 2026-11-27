import ClosureSystems.G2Product

/-!
# Lower half of Conjecture Θ for the actual count Davis.N

On any positive middle rank k, every subset of the next row is a valid upper history.
Its forced k-sites are among its hubs. The project's exact formula for closed families
with the lower ranks filled therefore dominates the entire one-row partition function.
For n ≥ 2 use k = ⌊n/2⌋; this gives the code lower bound on N for both parities.
-/

open Finset G2Product

namespace ThetaLower

variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem single_row_upper {k : ℕ} {D : Finset (Finset α)}
    (hD : D ⊆ powersetCard (k + 1) univ) : D ∈ upperFams α k := by
  have hc : ∀ X ∈ D, #X = k + 1 := fun _ hx => (mem_powersetCard.mp (hD hx)).2
  simp only [upperFams, mem_filter, mem_univ, true_and]
  refine ⟨fun X hx => by rw [hc X hx]; omega, ?_⟩
  intro X hx Y _ hg
  have he : X ∩ Y = X := eq_of_subset_of_card_le inter_subset_left (by
    rw [hc X hx]; omega)
  rwa [he]

private theorem forced_subset_hubs {k : ℕ} {D : Finset (Finset α)}
    (hD : D ⊆ powersetCard (k + 1) univ) : forced k D ⊆ hubsAt k D := by
  intro P hp
  obtain ⟨him, hcard⟩ := mem_filter.mp hp
  obtain ⟨⟨X,Y⟩, hXY, hP⟩ := mem_image.mp him
  obtain ⟨hx, hy⟩ := mem_product.mp hXY
  change X ∩ Y = P at hP
  subst P
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hcard⟩, ?_⟩
  have hne : X ≠ Y := by
    rintro rfl
    rw [inter_self] at hcard
    have hX : #X = k + 1 := (mem_powersetCard.mp (hD hx)).2
    omega
  exact one_lt_card.mpr ⟨X, mem_filter.mpr ⟨hx, inter_subset_left⟩,
    Y, mem_filter.mpr ⟨hy, inter_subset_right⟩, hne⟩

/-- The entire one-row partition count fits in the labelled closed-family count. -/
theorem zlev_le_closed (m : ℕ) : Zlev α (m + 1) ≤ #(Davis.ICFam α) := by
  apply le_trans _ (NK_le_N (α := α) (m + 1))
  rw [lemma0, Zlev]
  calc
    _ ≤ ∑ D ∈ (powersetCard (m + 1 + 1) (univ : Finset α)).powerset,
        2 ^ ((Fintype.card α).choose (m + 1) - #(forced (m + 1) D)) := by
      apply sum_le_sum
      intro D hD
      exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left
        (card_le_card (forced_subset_hubs (mem_powerset.mp hD))) _)
    _ ≤ _ := sum_le_sum_of_subset (fun _ hD => single_row_upper (mem_powerset.mp hD))

/-- For every n ≥ 2 the lower bound with the full integer ceiling holds for Davis.N n. -/
theorem lower_exact (n : ℕ) (hn : 2 ≤ n) :
    2 ^ (n.choose (n / 2) + (n.choose (n / 2 + 1) + n - 1) / n) ≤ Davis.N n := by
  obtain ⟨m, hm⟩ : ∃ m, n / 2 = m + 1 := ⟨n / 2 - 1, by omega⟩
  rw [hm]
  exact (zlev_lower n (m + 1) (by omega)).trans (zlev_le_closed (α := Fin n) m)

/-- Both parities, with no rounding loss: log₂ N(n) − K ≥ K/(n+2) for n ≥ 2. -/
theorem lower_log (n : ℕ) (hn : 2 ≤ n) :
    (n.choose (n / 2) : ℝ) + (n.choose (n / 2) : ℝ) / (n + 2) ≤
      Real.logb 2 (Davis.N n) := by
  let k := n / 2
  let K := n.choose k
  let U := n.choose (k + 1)
  let d := (U + n - 1) / n
  have hcoef : n * (k + 1) ≤ (n + 2) * (n - k) := by
    calc
      n * (k + 1) = n * k + n := by ring
      _ ≤ n * (n - k) + 2 * (n - k) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (by dsimp [k]; omega)) (by dsimp [k]; omega)
      _ = _ := by ring
  have hratio : K * n ≤ (n + 2) * U := by
    apply Nat.le_of_mul_le_mul_right (c := k + 1) _ (by omega)
    calc
      K * n * (k + 1) = K * (n * (k + 1)) := by ring
      _ ≤ K * ((n + 2) * (n - k)) := Nat.mul_le_mul_left _ hcoef
      _ = (n + 2) * (U * (k + 1)) := by
        change _ = (n + 2) * (n.choose (k + 1) * (k + 1))
        rw [Nat.choose_succ_right_eq]
        dsimp [K]
        ring
      _ = _ := by ring
  have hceil : U ≤ n * d := by
    dsimp [d]
    have := Nat.mod_lt (U + n - 1) (by omega : 0 < n)
    have := Nat.mod_add_div (U + n - 1) n
    omega
  have hKd : K ≤ d * (n + 2) := by
    apply Nat.le_of_mul_le_mul_right (c := n) _ (by omega)
    calc
      K * n ≤ (n + 2) * U := hratio
      _ ≤ (n + 2) * (n * d) := Nat.mul_le_mul_left _ hceil
      _ = _ := by ring
  have hd : (K : ℝ) / (n + 2) ≤ d := by
    apply (div_le_iff₀ (by positivity)).mpr
    exact_mod_cast hKd
  have hpow : (2 : ℝ) ^ (K + d) ≤ (Davis.N n : ℝ) := by
    exact_mod_cast lower_exact n hn
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hpow
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_add] at hlog
  exact (add_le_add le_rfl hd).trans hlog

end ThetaLower

