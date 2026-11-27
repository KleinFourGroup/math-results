import Mathlib
import ClosureSystems.Finner
import ClosureSystems.SoftEdgeBound

/-!
# Shearer's inequality with coverage deficits, from Finner's inequality

Let `𝓕` be a nonempty family of subsets of a finite ground set `G`, and `(S_j)_{j ∈ J}` windows in
`G`, each point `x` lying in `c(x) ≤ r` of them. Then (`shearer_deficit`)

    log₂ |𝓕| ≤ (1/r) Σ_j log₂ |𝓕|_{S_j}| + Σ_{x ∈ G} (1 - c(x)/r),

where `𝓕|_S = {D ∩ S : D ∈ 𝓕}` is the trace. With equal coverage this is the counting form of
Shearer's lemma; the deficit term charges one bit, scaled by `1 - c(x)/r`, for each under-covered
point.

This is the inequality (2) of results/long_exception_projection.md in counting form: the windows are
the random intervals `Π`, a site of rank `k+t` lies in a fraction `p_t ≤ p₀` of them, `r = p₀ · #Π`,
and the deficit is `Σ_t (1 - p_t/p₀) |C_t|`. The written proof uses the entropy chain rule; here the
padded form of Finner's inequality (`finner_padded`, which also gives Research/SoftEdgeBound.lean)
replaces it.
-/

open Finset

namespace ShearerDeficit

open SoftEdge

variable {X ι : Type*} [DecidableEq X] [DecidableEq ι]

/-- **Finner with padding**, for arbitrary nonnegative functions on the windows. -/
theorem finner_padded (U : Finset X) (V : Finset ι) (N : ι → Finset X) (k : ℕ) (hk : 0 < k)
    (hN : ∀ v ∈ V, N v ⊆ U) (hdeg : ∀ u ∈ U, deg V N u ≤ k) (g : ι → Finset X → ℝ)
    (hg : ∀ v ∈ V, ∀ T, 0 ≤ g v T) :
    ∑ D ∈ U.powerset, ∏ v ∈ V, g v (D ∩ N v) ≤
      (2:ℝ) ^ ((#U : ℝ) - (∑ v ∈ V, (#(N v) : ℝ)) / k) *
        ∏ v ∈ V, (∑ T ∈ (N v).powerset, g v T ^ k) ^ ((k : ℝ)⁻¹) := by
  set P := pads U V N k with hP
  set I : Finset (ι ⊕ (X × ℕ)) := V.disjSum P with hI
  let S : ι ⊕ (X × ℕ) → Finset X := Sum.elim N (fun p => {p.1})
  let f : ι ⊕ (X × ℕ) → Finset X → ℝ := Sum.elim g (fun _ _ => 1)
  have hS : ∀ i ∈ I, S i ⊆ U := by
    intro i hi
    rcases i with v | p
    · exact hN v (inl_mem_disjSum.mp hi)
    · have hp := inr_mem_disjSum.mp hi
      simp only [hP, pads, mem_filter, mem_product] at hp
      simp only [S, Sum.elim_inr, singleton_subset_iff]; exact hp.1.1
  have hcov : ∀ x ∈ U, #(I.filter (fun i => x ∈ S i)) = k := by
    intro x hx
    have h2 : #(P.filter (fun p => x = p.1)) = k - deg V N x := by
      have : P.filter (fun p => x = p.1) =
          (range (k - deg V N x)).map ⟨fun t => (x, t), fun a b h => by simpa using h⟩ := by
        ext ⟨y, t⟩
        simp only [hP, pads, mem_filter, mem_product, mem_range, mem_map]
        constructor
        · rintro ⟨⟨⟨_, _⟩, htd⟩, rfl⟩; exact ⟨t, htd, rfl⟩
        · rintro ⟨t', ht', h⟩
          have h' : x = y ∧ t' = t := by
            change (x, t') = (y, t) at h; exact Prod.mk.inj h
          obtain ⟨rfl, rfl⟩ := h'
          exact ⟨⟨⟨hx, by omega⟩, ht'⟩, rfl⟩
      rw [this, card_map, card_range]
    have hsplit : I.filter (fun i => x ∈ S i) =
        (V.filter (fun v => x ∈ N v)).disjSum (P.filter (fun p => x = p.1)) := by
      ext i; rcases i with v | p <;> simp [hI, S]
    rw [hsplit, card_disjSum, h2]
    have := hdeg x hx
    unfold deg at this ⊢
    omega
  have hf : ∀ i ∈ I, ∀ T, 0 ≤ f i T := by
    intro i hi T; rcases i with v | p
    · exact hg v (inl_mem_disjSum.mp hi) T
    · simp [f]
  have hfin := Finner.finner I k hk U S f hS hcov hf
  have hL : ∀ D, ∏ i ∈ I, f i (D ∩ S i) = ∏ v ∈ V, g v (D ∩ N v) := by
    intro D; rw [prod_disjSum]; simp [f, S]
  have hpadsum : ∀ p : X × ℕ, (∑ T ∈ ({p.1} : Finset X).powerset, (1:ℝ) ^ k) = 2 := by
    intro p; simp [sum_const, card_powerset]
  have hR : ∏ i ∈ I, (∑ T ∈ (S i).powerset, f i T ^ k) ^ ((k : ℝ)⁻¹) =
      (∏ v ∈ V, (∑ T ∈ (N v).powerset, g v T ^ k) ^ ((k : ℝ)⁻¹)) *
        ((2:ℝ) ^ ((k : ℝ)⁻¹)) ^ #P := by
    rw [prod_disjSum]; congr 1
    simp only [S, f, Sum.elim_inr, hpadsum, prod_const]
  have hcardP : (#P : ℝ) = k * #U - ∑ v ∈ V, (#(N v) : ℝ) := by
    have h1 : #P + ∑ u ∈ U, deg V N u = k * #U := by
      rw [card_pads, ← sum_add_distrib]
      rw [show k * #U = ∑ u ∈ U, k by rw [sum_const, smul_eq_mul, mul_comm]]
      apply sum_congr rfl; intro u hu; have := hdeg u hu; omega
    rw [sum_deg hN] at h1
    have h1' : (#P : ℝ) + (∑ v ∈ V, #(N v) : ℕ) = k * #U := by exact_mod_cast h1
    push_cast at h1'
    linarith
  have hexp : ((2:ℝ) ^ ((k : ℝ)⁻¹)) ^ #P = (2:ℝ) ^ ((#U : ℝ) - (∑ v ∈ V, (#(N v) : ℝ)) / k) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), hcardP]
    congr 1
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    field_simp
  calc ∑ D ∈ U.powerset, ∏ v ∈ V, g v (D ∩ N v)
      = ∑ D ∈ U.powerset, ∏ i ∈ I, f i (D ∩ S i) := by simp only [hL]
    _ ≤ _ := hfin
    _ = _ := by rw [hR, hexp, mul_comm]

/-- **Shearer's inequality with coverage deficits.** -/
theorem shearer_deficit (G : Finset X) (𝓕 : Finset (Finset X)) (h𝓕 : ∀ D ∈ 𝓕, D ⊆ G)
    (h𝓕ne : 𝓕.Nonempty) (J : Finset ι) (S : ι → Finset X) (hS : ∀ j ∈ J, S j ⊆ G)
    (r : ℕ) (hr : 0 < r) (hcov : ∀ x ∈ G, deg J S x ≤ r) :
    Real.logb 2 #𝓕 ≤
      (r : ℝ)⁻¹ * ∑ j ∈ J, Real.logb 2 #(𝓕.image (· ∩ S j)) +
        ∑ x ∈ G, (1 - (deg J S x : ℝ) / r) := by
  set tr : ι → Finset (Finset X) := fun j => 𝓕.image (· ∩ S j) with htr
  set g : ι → Finset X → ℝ := fun j T => if T ∈ tr j then 1 else 0 with hg
  have hg0 : ∀ j ∈ J, ∀ T, 0 ≤ g j T := by intro j _ T; simp only [hg]; split_ifs <;> norm_num
  have hfp := finner_padded G J S r hr hS hcov g hg0
  have hrR : (0:ℝ) < r := by exact_mod_cast hr
  -- the left side counts at least the members of 𝓕
  have hlow : (#𝓕 : ℝ) ≤ ∑ D ∈ G.powerset, ∏ j ∈ J, g j (D ∩ S j) := by
    calc (#𝓕 : ℝ) = ∑ D ∈ 𝓕, ∏ j ∈ J, g j (D ∩ S j) := by
          rw [card_eq_sum_ones, Nat.cast_sum]
          apply sum_congr rfl; intro D hD
          rw [Nat.cast_one]; symm
          apply prod_eq_one; intro j _
          simp only [hg, htr, mem_image]
          rw [if_pos ⟨D, hD, rfl⟩]
      _ ≤ ∑ D ∈ G.powerset, ∏ j ∈ J, g j (D ∩ S j) := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro D hD; exact mem_powerset.mpr (h𝓕 D hD)
          · intro D _ _; apply prod_nonneg; intro j hj; exact hg0 j hj _
  -- each local factor is the size of the trace
  have htrace : ∀ j ∈ J, (∑ T ∈ (S j).powerset, g j T ^ r) = #(tr j) := by
    intro j hj
    have hsub : tr j ⊆ (S j).powerset := by
      intro T hT
      simp only [htr, mem_image] at hT
      obtain ⟨D, _, rfl⟩ := hT
      exact mem_powerset.mpr inter_subset_right
    simp only [hg]
    rw [show (∑ T ∈ (S j).powerset, (if T ∈ tr j then (1:ℝ) else 0) ^ r) =
        ∑ T ∈ (S j).powerset, (if T ∈ tr j then (1:ℝ) else 0) by
          apply sum_congr rfl; intro T _; split_ifs <;> simp [hr.ne']]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext T; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
  have htrpos : ∀ j ∈ J, (0:ℝ) < #(tr j) := by
    intro j _
    obtain ⟨D, hD⟩ := h𝓕ne
    exact_mod_cast card_pos.mpr ⟨D ∩ S j, mem_image.mpr ⟨D, hD, rfl⟩⟩
  have hmain : (#𝓕 : ℝ) ≤ (2:ℝ) ^ ((#G : ℝ) - (∑ j ∈ J, (#(S j) : ℝ)) / r) *
      ∏ j ∈ J, ((#(tr j) : ℝ)) ^ ((r : ℝ)⁻¹) := by
    calc (#𝓕 : ℝ) ≤ _ := hlow
      _ ≤ _ := hfp
      _ = _ := by
          congr 1
          apply prod_congr rfl; intro j hj; rw [htrace j hj]
  have hFpos : (0:ℝ) < #𝓕 := by exact_mod_cast card_pos.mpr h𝓕ne
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) hFpos hmain
  rw [Real.logb_mul (by positivity) (by
        apply ne_of_gt; apply prod_pos; intro j hj; exact Real.rpow_pos_of_pos (htrpos j hj) _),
      Real.logb_rpow (by norm_num) (by norm_num), Real.logb_prod _ _ (by
        intro j hj; exact ne_of_gt (Real.rpow_pos_of_pos (htrpos j hj) _))] at hlog
  have hsum : ∑ j ∈ J, Real.logb 2 ((#(tr j) : ℝ) ^ ((r : ℝ)⁻¹)) =
      (r : ℝ)⁻¹ * ∑ j ∈ J, Real.logb 2 #(tr j) := by
    rw [mul_sum]; apply sum_congr rfl; intro j hj
    rw [Real.logb_rpow_eq_mul_logb_of_pos (htrpos j hj)]
  have hdefs : (#G : ℝ) - (∑ j ∈ J, (#(S j) : ℝ)) / r = ∑ x ∈ G, (1 - (deg J S x : ℝ) / r) := by
    have h := sum_deg (U := G) (V := J) (N := S) hS
    have h' : (∑ x ∈ G, (deg J S x : ℝ)) = ∑ j ∈ J, (#(S j) : ℝ) := by exact_mod_cast h
    rw [sum_sub_distrib, ← sum_div, h']
    simp
  rw [hsum, hdefs] at hlog
  linarith

end ShearerDeficit

