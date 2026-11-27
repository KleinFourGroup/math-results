import ClosureSystems.AcquiredPointLift

/-!
# Covering actual endpoint events by the first eligible pivot

Choose candidate pivots I (height, site) and a required extension at each one.
Any live endpoint with a previously eligible pivot is covered by the charge of
the first such pivot, or by an exceptional endpoint omitting its chosen points.
The exception sum is kept separate. The initial event G may fix a lifted start.
-/

open Finset ChainModel StoppedDyadCharge AcquiredPointLift
open scoped Classical
namespace StoppedEndpointCover
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem first {I : Finset (ℕ × Finset α)} (τ : Ordering α) {b : ℕ}
    (hit : ∃ i ∈ I, i.1 ≤ b ∧ pre τ i.1 = i.2) :
    ∃ i ∈ I, i.1 ≤ b ∧ pre τ i.1 = i.2 ∧ noEarlier I i.1 (pre τ) := by
  let A := I.filter (fun i => i.1 ≤ b ∧ pre τ i.1 = i.2)
  have hne : A.Nonempty := by simpa [A, filter_nonempty_iff] using hit
  obtain ⟨i, hi, hmin⟩ := A.exists_min_image Prod.fst hne
  obtain ⟨hiI, hib, hsite⟩ := mem_filter.mp hi
  refine ⟨i, hiI, hib, hsite, ?_⟩
  intro j hj hji hy
  have ha : j ∈ A := mem_filter.mpr ⟨hj, hji.le.trans hib, hy⟩
  exact (not_le_of_gt hji) (hmin j ha)

lemma count_le_sum {β : Type*} [DecidableEq β] (I : Finset β)
    (P B : Ordering α → Prop) (A : β → Ordering α → Prop)
    [DecidablePred P] [DecidablePred B] [∀ i, DecidablePred (A i)]
    (h : ∀ τ, P τ → B τ ∨ ∃ i ∈ I, A i τ) :
    count P ≤ count B + ∑ i ∈ I, count (A i) := by
  have hsub : univ.filter P ⊆ (univ.filter B) ∪ I.biUnion (fun i => univ.filter (A i)) := by
    intro τ ht
    rcases h τ (mem_filter.mp ht).2 with hb | ⟨i, hi, ha⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hb⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_univ _, ha⟩⟩)
  have hn := (card_le_card hsub).trans ((card_union_le ..).trans
    (Nat.add_le_add_left (card_biUnion_le (s := I) (t := fun i => univ.filter (A i))) _))
  unfold count
  exact_mod_cast hn

/-- A pivot seen by height b(t) may have different labels from the very first
pivot. Only the first pivot's required extension is used to price good endpoints. -/
theorem endpoint_cover (C : Finset (Finset α)) (I : Finset (ℕ × Finset α))
    (S : ℕ × Finset α → Finset α) (lo : ℕ × Finset α → ℕ) (ts : Finset ℕ) {H L e d : ℕ}
    (G : Path α → Prop) [DecidablePred G] (hG : ∀ i ∈ I, Past G i.1)
    (hsub : ∀ i ∈ I, i.2 ⊆ S i) (hsite : ∀ i ∈ I, #i.2 = i.1)
    (hsize : ∀ i ∈ I, #(S i) = i.1 + (e+d))
    (hlo : ∀ i ∈ I, i.1 + (e+d) ≤ lo i) (hH : H ≤ Fintype.card α)
    (z : ℕ → ℕ) (hz : ∀ i ∈ I, ∀ t ∈ Icc (lo i) H, 0 < z t ∧ t-i.1 ≤ 2*z t ∧ z t ≤ L)
    {r M : ℝ} (hr : r < 1) (hret : ∀ i ∈ I, Returns C (lo i) H r)
    (hM : 0 ≤ M) (hcap : ∀ i ∈ I, cap (Fintype.card α) i.1 L e d / (1-r) ≤ M)
    (b : ℕ → ℕ) (bounds : ∀ t ∈ ts, ∀ i ∈ I, i.1 ≤ b t → t ∈ Icc (lo i) H)
    (want bad : ℕ → Ordering α → Prop) [∀ t, DecidablePred (want t)] [∀ t, DecidablePred (bad t)]
    (wantHit : ∀ t ∈ ts, ∀ τ, want t τ → G (pre τ) ∧ pre τ t ∈ C ∧
      ∃ i ∈ I, i.1 ≤ b t ∧ pre τ i.1 = i.2)
    (recover : ∀ t ∈ ts, ∀ τ, want t τ → ¬bad t τ → ∀ i ∈ I, i.1 ≤ b t →
      pre τ i.1 = i.2 → noEarlier I i.1 (pre τ) → S i ⊆ pre τ t) :
    ∑ t ∈ ts, (Fintype.card α : ℝ) / (z t : ℝ)^e * count (want t) ≤
      count (fun τ => G (pre τ)) * M +
        ∑ t ∈ ts, (Fintype.card α : ℝ) / (z t : ℝ)^e * count (bad t) := by
  let W (t : ℕ) := (Fintype.card α : ℝ) / (z t : ℝ)^e
  let E (i : ℕ × Finset α) (t : ℕ) (τ : Ordering α) :=
    pre τ i.1 = i.2 ∧ (G (pre τ) ∧ noEarlier I i.1 (pre τ)) ∧ S i ⊆ pre τ t ∧ pre τ t ∈ C
  have coverage (t : ℕ) (ht : t ∈ ts) : count (want t) ≤ count (bad t) +
      ∑ i ∈ I, (if t ∈ Icc (lo i) H then count (E i t) else 0) := by
    calc
      _ ≤ count (bad t) + ∑ i ∈ I, count (fun τ => t ∈ Icc (lo i) H ∧ E i t τ) := by
        apply count_le_sum
        intro τ h
        by_cases hb : bad t τ
        · exact Or.inl hb
        obtain ⟨hg, hC, hit⟩ := wantHit t ht τ h
        obtain ⟨i, hi, hbound, hpre, hfirst⟩ := first τ hit
        exact Or.inr ⟨i, hi, bounds t ht i hi hbound, hpre, ⟨hg,hfirst⟩,
          recover t ht τ h hb i hi hbound hpre hfirst, hC⟩
      _ = _ := by
        congr 1
        apply sum_congr rfl
        intro i hi
        by_cases h : t ∈ Icc (lo i) H <;> simp [h, count]
  have hsum := sum_le_sum (s := ts) (fun t ht =>
    mul_le_mul_of_nonneg_left (coverage t ht) (show 0 ≤ W t by unfold W; positivity))
  simp only [mul_add, mul_sum, sum_add_distrib] at hsum
  rw [sum_comm (s := ts) (t := I)] at hsum
  have each (i : ℕ × Finset α) : ∑ t ∈ ts, W t * (if t ∈ Icc (lo i) H then count (E i t) else 0) ≤
      ∑ t ∈ Icc (lo i) H, W t * count (E i t) := by
    simp only [mul_ite, mul_zero, ← sum_filter]
    apply sum_le_sum_of_subset_of_nonneg (fun t ht => (mem_filter.mp ht).2)
    intro t _ _
    unfold W count
    positivity
  have hprice := first_pivot_charge C I S lo G hG hsub hsite hsize hlo hH z hz hr hret hM hcap
  change (∑ t ∈ ts, W t * count (want t)) ≤ _ + ∑ t ∈ ts, W t * count (bad t)
  change (∑ i ∈ I, ∑ t ∈ Icc (lo i) H, W t * count (E i t)) ≤ _ at hprice
  linarith [sum_le_sum (s := I) (fun i _ => each i)]

end StoppedEndpointCover
