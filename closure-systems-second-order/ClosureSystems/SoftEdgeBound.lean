import Mathlib
import ClosureSystems.Finner

/-!
# The bipartite soft-edge bound (results/short_lower_certificates.md, (3))

A bipartite graph has left vertices `U`, right vertices `V`, and neighborhoods `N v ⊆ U`. Every left
vertex lies in at most `k` neighborhoods and every neighborhood has at most `k` points; `e` is the
number of edges. For a subset `S = D ⊔ E` (`D ⊆ U`, `E ⊆ V`) the number of edges inside `S` is
`Σ_{v ∈ E} |D ∩ N v|`, so the soft count `Σ_S 2^{-β e(S)}` equals
`Σ_{D ⊆ U} Π_{v ∈ V} (1 + 2^{-β |D ∩ N v|})` (`soft_count_eq`).

* `soft_finner`: Finner's inequality with exponent `k`, after padding each left vertex `u` with
  `k - deg u` singleton sets, gives
    soft count ≤ 2^{|U| - e/k} · Π_v (Σ_{T ⊆ N v} (1 + 2^{-β|T|})^k)^{1/k}.
* `local_sum`: with `β = 32 log₂ k / k` and `|N v| ≤ k`, `k ≥ 2`, each local sum is at most `6 · 2^k`.
* `soft_edge_bound`: hence soft count ≤ 2^{|U| + |V| - e/k} · 6^{|V|/k}, i.e.
    log₂ Σ_S 2^{-β e(S)} ≤ N - e/k + (log₂ 6) |V|/k,   N = |U| + |V|.

This is inequality (3) of results/short_lower_certificates.md, with explicit constants `C₃ = 32` and
`O(N/k) ≤ 2.59 N/k`. The written proof uses entropy and Shearer's inequality; here Finner's
inequality (Research/Finner.lean) replaces them.
-/

open Finset

namespace SoftEdge

variable {X ι : Type*} [DecidableEq X] [DecidableEq ι]

/-- The degree of a left vertex. -/
def deg (V : Finset ι) (N : ι → Finset X) (u : X) : ℕ := #(V.filter (fun v => u ∈ N v))

/-- Padding: `k - deg u` singleton copies of each left vertex `u`. -/
def pads (U : Finset X) (V : Finset ι) (N : ι → Finset X) (k : ℕ) : Finset (X × ℕ) :=
  (U ×ˢ range k).filter (fun p => p.2 < k - deg V N p.1)

/-- The left side is the soft count over all subsets of `U ⊔ V`. -/
lemma soft_count_eq (U : Finset X) (V : Finset ι) (N : ι → Finset X) (β : ℝ) :
    ∑ D ∈ U.powerset, ∏ v ∈ V, (1 + (2:ℝ) ^ (-(β * #(D ∩ N v)))) =
      ∑ D ∈ U.powerset, ∑ E ∈ V.powerset, (2:ℝ) ^ (-(β * ∑ v ∈ E, (#(D ∩ N v) : ℝ))) := by
  apply sum_congr rfl; intro D _
  rw [prod_one_add]
  apply sum_congr rfl; intro E _
  rw [← Real.rpow_sum_of_pos (by norm_num : (0:ℝ) < 2), mul_sum, ← sum_neg_distrib]

lemma card_pads (U : Finset X) (V : Finset ι) (N : ι → Finset X) (k : ℕ) :
    #(pads U V N k) = ∑ u ∈ U, (k - deg V N u) := by
  rw [pads, card_filter, sum_product]
  apply sum_congr rfl; intro u _
  rw [← card_filter]
  have : (range k).filter (· < k - deg V N u) = range (k - deg V N u) := by
    ext t; simp only [mem_filter, mem_range]; omega
  rw [this, card_range]

lemma sum_deg {U : Finset X} {V : Finset ι} {N : ι → Finset X} (hN : ∀ v ∈ V, N v ⊆ U) :
    ∑ u ∈ U, deg V N u = ∑ v ∈ V, #(N v) := by
  simp only [deg, card_filter]
  rw [sum_comm]
  apply sum_congr rfl; intro v hv
  rw [← card_filter]
  congr 1; ext u; simp only [mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨hN v hv h, h⟩⟩

/-- **Finner with padding.** -/
theorem soft_finner (U : Finset X) (V : Finset ι) (N : ι → Finset X) (k : ℕ) (hk : 0 < k)
    (hN : ∀ v ∈ V, N v ⊆ U) (hdeg : ∀ u ∈ U, deg V N u ≤ k) (β : ℝ) :
    ∑ D ∈ U.powerset, ∏ v ∈ V, (1 + (2:ℝ) ^ (-(β * #(D ∩ N v)))) ≤
      (2:ℝ) ^ ((#U : ℝ) - (∑ v ∈ V, (#(N v) : ℝ)) / k) *
        ∏ v ∈ V, (∑ T ∈ (N v).powerset, (1 + (2:ℝ) ^ (-(β * #T))) ^ k) ^ ((k : ℝ)⁻¹) := by
  set P := pads U V N k with hP
  set I : Finset (ι ⊕ (X × ℕ)) := V.disjSum P with hI
  let S : ι ⊕ (X × ℕ) → Finset X := Sum.elim N (fun p => {p.1})
  let f : ι ⊕ (X × ℕ) → Finset X → ℝ :=
    Sum.elim (fun _ T => 1 + (2:ℝ) ^ (-(β * #T))) (fun _ _ => 1)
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
    intro i _ T; rcases i with v | p
    · simp only [f, Sum.elim_inl]; positivity
    · simp [f]
  have hfin := Finner.finner I k hk U S f hS hcov hf
  have hL : ∀ D, ∏ i ∈ I, f i (D ∩ S i) = ∏ v ∈ V, (1 + (2:ℝ) ^ (-(β * #(D ∩ N v)))) := by
    intro D; rw [prod_disjSum]; simp [f, S]
  have hpadsum : ∀ p : X × ℕ, (∑ T ∈ ({p.1} : Finset X).powerset, (1:ℝ) ^ k) = 2 := by
    intro p; simp [sum_const, card_powerset]
  have hR : ∏ i ∈ I, (∑ T ∈ (S i).powerset, f i T ^ k) ^ ((k : ℝ)⁻¹) =
      (∏ v ∈ V, (∑ T ∈ (N v).powerset, (1 + (2:ℝ) ^ (-(β * #T))) ^ k) ^ ((k : ℝ)⁻¹)) *
        ((2:ℝ) ^ ((k : ℝ)⁻¹)) ^ #P := by
    rw [prod_disjSum]; congr 1
    simp only [S, f, Sum.elim_inr, hpadsum, prod_const]
  -- the padding exponent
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
  calc ∑ D ∈ U.powerset, ∏ v ∈ V, (1 + (2:ℝ) ^ (-(β * #(D ∩ N v))))
      = ∑ D ∈ U.powerset, ∏ i ∈ I, f i (D ∩ S i) := by simp only [hL]
    _ ≤ _ := hfin
    _ = _ := by rw [hR, hexp, mul_comm]

/-! ## The local sum -/

lemma two_rpow_neg_le {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : (2:ℝ) ^ (-y) ≤ 1 - y / 2 := by
  have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 - y) (w₂ := y) (p₁ := 1) (p₂ := 1 / 2)
    (by linarith) hy0 (by norm_num) (by norm_num) (by ring)
  rw [Real.one_rpow, one_mul, one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
    at h
  linarith

lemma one_sub_le_two_rpow_neg {x : ℝ} (hx : 0 ≤ x) : 1 - x ≤ (2:ℝ) ^ (-x) := by
  rw [Real.rpow_def_of_pos (by norm_num)]
  have h1 := Real.add_one_le_exp (Real.log 2 * -x)
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9; linarith
  have h3 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  nlinarith

/-- `2^{-(c · logb 2 k)} = (k^c)⁻¹`. -/
lemma two_rpow_neg_logb {k : ℕ} (hk : 0 < k) (c : ℕ) :
    (2:ℝ) ^ (-((c : ℝ) * Real.logb 2 k)) = ((k : ℝ) ^ c)⁻¹ := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  rw [Real.rpow_neg (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
    Real.rpow_logb (by norm_num) (by norm_num) hk', Real.rpow_natCast]

/-- The partial binomial sum: `Σ_{i ≤ m} C(d,i) ≤ 15^m (16/15)^d`. -/
lemma partial_binom (d m : ℕ) :
    ∑ i ∈ range (d + 1), (if i ≤ m then (d.choose i : ℝ) else 0) ≤
      (15:ℝ) ^ m * (16 / 15 : ℝ) ^ d := by
  have hbin : (16 / 15 : ℝ) ^ d = ∑ i ∈ range (d + 1), (1 / 15 : ℝ) ^ i * (d.choose i : ℝ) := by
    rw [show (16 / 15 : ℝ) = 1 / 15 + 1 by norm_num, add_pow]
    simp
  rw [hbin, mul_sum]
  apply sum_le_sum; intro i _
  split_ifs with him
  · have : (1:ℝ) ≤ 15 ^ m * (1 / 15) ^ i := by
      rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
      exact pow_le_pow_right₀ (by norm_num) him
    calc (d.choose i : ℝ) = 1 * d.choose i := by ring
      _ ≤ 15 ^ m * (1 / 15) ^ i * d.choose i := by gcongr
      _ = _ := by ring
  · positivity

/-- **The local sum.** With `β = 32 log₂ k / k`, `d ≤ k` and `k ≥ 2`:
`Σ_{i ≤ d} C(d,i) (1 + 2^{-βi})^k ≤ 6 · 2^k`. -/
theorem local_sum (d k : ℕ) (hdk : d ≤ k) (hk : 2 ≤ k) :
    ∑ i ∈ range (d + 1), (d.choose i : ℝ) * (1 + (2:ℝ) ^ (-(32 * Real.logb 2 k / k * i))) ^ k ≤
      6 * 2 ^ k := by
  have hk0 : 0 < k := by omega
  have hkR : (0:ℝ) < k := by exact_mod_cast hk0
  have hk2 : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hlog : 0 ≤ Real.logb 2 k := Real.logb_nonneg (by norm_num) (by linarith)
  set β : ℝ := 32 * Real.logb 2 k / k with hβ
  have hβ0 : 0 ≤ β := by positivity
  set m := k / 16 with hm
  -- three pieces bounding each term
  have hterm : ∀ i ∈ range (d + 1),
      (d.choose i : ℝ) * (1 + (2:ℝ) ^ (-(β * i))) ^ k ≤
        2 ^ k * (1 / 2) ^ i + (if i ≤ m then (d.choose i : ℝ) else 0) * (3 / 2) ^ k +
          3 * d.choose i := by
    intro i _
    set t : ℝ := β * i with ht
    have ht0 : 0 ≤ t := by positivity
    set q : ℝ := (2:ℝ) ^ (-t) with hq
    have hq0 : 0 ≤ q := by positivity
    have hcpos : (0:ℝ) ≤ d.choose i := by positivity
    have hA : 0 ≤ (2:ℝ) ^ k * (1 / 2) ^ i := by positivity
    have hB : 0 ≤ (if i ≤ m then (d.choose i : ℝ) else 0) * (3 / 2) ^ k := by
      split_ifs <;> positivity
    have hC : 0 ≤ 3 * (d.choose i : ℝ) := by positivity
    by_cases ht1 : t ≤ 1
    · -- small exponent: the factor ((1+q)/2)^k is at most k^{-8i}
      have h1 : 1 + q ≤ 2 * (2:ℝ) ^ (-(t / 4)) := by
        have := two_rpow_neg_le ht0 ht1
        have := one_sub_le_two_rpow_neg (x := t / 4) (by positivity)
        linarith
      have h2 : (1 + q) ^ k ≤ 2 ^ k * ((k : ℝ) ^ (8 * i))⁻¹ := by
        calc (1 + q) ^ k ≤ (2 * (2:ℝ) ^ (-(t / 4))) ^ k := by gcongr
          _ = 2 ^ k * ((2:ℝ) ^ (-(t / 4))) ^ k := by rw [mul_pow]
          _ = 2 ^ k * (2:ℝ) ^ (-(((8 * i : ℕ) : ℝ) * Real.logb 2 k)) := by
              congr 1
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
              congr 1
              simp only [ht, hβ]; push_cast; field_simp; ring
          _ = 2 ^ k * ((k : ℝ) ^ (8 * i))⁻¹ := by rw [two_rpow_neg_logb hk0]
      have h3 : (d.choose i : ℝ) ≤ (k : ℝ) ^ i := by
        have := Nat.choose_le_pow d i
        calc (d.choose i : ℝ) ≤ (d : ℝ) ^ i := by exact_mod_cast this
          _ ≤ (k : ℝ) ^ i := by gcongr
      have h4 : (k : ℝ) ^ i * ((k : ℝ) ^ (8 * i))⁻¹ ≤ (1 / 2) ^ i := by
        rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), pow_mul, ← mul_pow]
        apply pow_le_pow_left₀ (by positivity)
        have hk8 : (2:ℝ) ^ 7 ≤ (k : ℝ) ^ 7 := by gcongr
        calc (k : ℝ) = 1 * k := by ring
          _ ≤ (1 / 2 * (k : ℝ) ^ 7) * k := by
              gcongr; nlinarith [hk8]
          _ = 1 / 2 * (k : ℝ) ^ 8 := by ring
      calc (d.choose i : ℝ) * (1 + q) ^ k ≤ (k : ℝ) ^ i * (2 ^ k * ((k : ℝ) ^ (8 * i))⁻¹) := by
            gcongr
        _ = 2 ^ k * ((k : ℝ) ^ i * ((k : ℝ) ^ (8 * i))⁻¹) := by ring
        _ ≤ 2 ^ k * (1 / 2) ^ i := by gcongr
        _ ≤ _ := by linarith
    · push_neg at ht1
      by_cases him : i ≤ m
      · -- middle range: q < 1/2
        have hq2 : q ≤ 1 / 2 := by
          have : (2:ℝ) ^ (-t) ≤ (2:ℝ) ^ (-(1:ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          rw [Real.rpow_neg_one] at this; simp only [hq]; linarith
        have : (1 + q) ^ k ≤ (3 / 2) ^ k := by gcongr; linarith
        rw [if_pos him]
        calc (d.choose i : ℝ) * (1 + q) ^ k ≤ (d.choose i : ℝ) * (3 / 2) ^ k := by gcongr
          _ ≤ _ := by linarith
      · -- large range: q ≤ k^{-2}
        have hmi : (k : ℝ) / 16 ≤ i := by
          have : k < 16 * i := by omega
          have : (k : ℝ) < 16 * i := by exact_mod_cast this
          linarith
        have htk : 2 * Real.logb 2 k ≤ t := by
          simp only [ht, hβ]
          rw [div_mul_eq_mul_div, le_div_iff₀ hkR]
          nlinarith
        have hq2 : q ≤ ((k : ℝ) ^ 2)⁻¹ := by
          have : (2:ℝ) ^ (-t) ≤ (2:ℝ) ^ (-(((2 : ℕ) : ℝ) * Real.logb 2 k)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
          rw [two_rpow_neg_logb hk0] at this; simpa [hq] using this
        have hpow : (1 + q) ^ k ≤ 3 := by
          calc (1 + q) ^ k ≤ (Real.exp q) ^ k := by
                gcongr; linarith [Real.add_one_le_exp q]
            _ = Real.exp (q * k) := by rw [← Real.exp_nat_mul]; ring_nf
            _ ≤ Real.exp 1 := by
                apply Real.exp_le_exp.mpr
                calc q * k ≤ ((k : ℝ) ^ 2)⁻¹ * k := by gcongr
                  _ = (k : ℝ)⁻¹ := by field_simp
                  _ ≤ 1 := by rw [inv_le_one₀ hkR]; linarith
            _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith
        calc (d.choose i : ℝ) * (1 + q) ^ k ≤ (d.choose i : ℝ) * 3 := by gcongr
          _ ≤ _ := by linarith
  -- sum the three pieces
  have hgeom : ∑ i ∈ range (d + 1), (1 / 2 : ℝ) ^ i ≤ 2 := by
    have := geom_sum_eq (show (1 / 2 : ℝ) ≠ 1 by norm_num) (d + 1)
    rw [this]
    have : (0:ℝ) ≤ (1 / 2) ^ (d + 1) := by positivity
    rw [div_le_iff_of_neg (by norm_num)]; linarith
  have hmid : (∑ i ∈ range (d + 1), (if i ≤ m then (d.choose i : ℝ) else 0)) * (3 / 2) ^ k ≤
      2 ^ k := by
    have hpb := partial_binom d m
    have h15 : (15:ℝ) ^ m ≤ (119 / 100 : ℝ) ^ k := by
      calc (15:ℝ) ^ m ≤ ((119 / 100 : ℝ) ^ 16) ^ m := by gcongr; norm_num
        _ = (119 / 100 : ℝ) ^ (16 * m) := by rw [pow_mul]
        _ ≤ (119 / 100 : ℝ) ^ k := by
            apply pow_le_pow_right₀ (by norm_num); omega
    have h16 : (16 / 15 : ℝ) ^ d ≤ (16 / 15 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hdk
    calc (∑ i ∈ range (d + 1), (if i ≤ m then (d.choose i : ℝ) else 0)) * (3 / 2) ^ k
        ≤ ((15:ℝ) ^ m * (16 / 15 : ℝ) ^ d) * (3 / 2) ^ k := by gcongr
      _ ≤ ((119 / 100 : ℝ) ^ k * (16 / 15 : ℝ) ^ k) * (3 / 2) ^ k := by gcongr
      _ = (119 / 100 * (16 / 15) * (3 / 2) : ℝ) ^ k := by rw [mul_pow, mul_pow]
      _ ≤ 2 ^ k := by gcongr; norm_num
  have hall : ∑ i ∈ range (d + 1), (d.choose i : ℝ) ≤ 2 ^ k := by
    have := Nat.sum_range_choose d
    have h' : (∑ i ∈ range (d + 1), (d.choose i : ℝ)) = 2 ^ d := by exact_mod_cast this
    rw [h']; exact pow_le_pow_right₀ (by norm_num) hdk
  calc ∑ i ∈ range (d + 1), (d.choose i : ℝ) * (1 + (2:ℝ) ^ (-(β * i))) ^ k
      ≤ ∑ i ∈ range (d + 1), (2 ^ k * (1 / 2) ^ i +
          (if i ≤ m then (d.choose i : ℝ) else 0) * (3 / 2) ^ k + 3 * d.choose i) :=
        sum_le_sum hterm
    _ = 2 ^ k * ∑ i ∈ range (d + 1), (1 / 2 : ℝ) ^ i +
          (∑ i ∈ range (d + 1), (if i ≤ m then (d.choose i : ℝ) else 0)) * (3 / 2) ^ k +
          3 * ∑ i ∈ range (d + 1), (d.choose i : ℝ) := by
        rw [sum_add_distrib, sum_add_distrib, mul_sum, sum_mul, mul_sum]
    _ ≤ 2 ^ k * 2 + 2 ^ k + 3 * 2 ^ k := by gcongr
    _ = 6 * 2 ^ k := by ring

/-- **The bipartite soft-edge bound.** With `β = 32 log₂ k / k`, `k ≥ 2`, all degrees `≤ k`:
  Σ_{D ⊆ U} Π_{v ∈ V} (1 + 2^{-β|D ∩ N v|}) ≤ 2^{|U| + |V| - e/k} · 6^{|V|/k}. -/
theorem soft_edge_bound (U : Finset X) (V : Finset ι) (N : ι → Finset X) (k : ℕ) (hk : 2 ≤ k)
    (hN : ∀ v ∈ V, N v ⊆ U) (hNk : ∀ v ∈ V, #(N v) ≤ k) (hdeg : ∀ u ∈ U, deg V N u ≤ k) :
    ∑ D ∈ U.powerset, ∏ v ∈ V, (1 + (2:ℝ) ^ (-(32 * Real.logb 2 k / k * #(D ∩ N v)))) ≤
      (2:ℝ) ^ ((#U : ℝ) + #V - (∑ v ∈ V, (#(N v) : ℝ)) / k) * (6:ℝ) ^ ((#V : ℝ) / k) := by
  have hk0 : 0 < k := by omega
  have hkR : (0:ℝ) < k := by exact_mod_cast hk0
  set β : ℝ := 32 * Real.logb 2 k / k
  have hloc : ∀ v ∈ V,
      (∑ T ∈ (N v).powerset, (1 + (2:ℝ) ^ (-(β * #T))) ^ k) ^ ((k : ℝ)⁻¹) ≤
        (6 * 2 ^ k : ℝ) ^ ((k : ℝ)⁻¹) := by
    intro v hv
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    rw [sum_powerset_apply_card (fun i => (1 + (2:ℝ) ^ (-(β * i))) ^ k)]
    simp only [nsmul_eq_mul]
    exact local_sum _ k (hNk v hv) hk
  have hroot : (6 * 2 ^ k : ℝ) ^ ((k : ℝ)⁻¹) = (6:ℝ) ^ ((k : ℝ)⁻¹) * 2 := by
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num), mul_inv_cancel₀ hkR.ne', Real.rpow_one]
  calc _ ≤ (2:ℝ) ^ ((#U : ℝ) - (∑ v ∈ V, (#(N v) : ℝ)) / k) *
        ∏ v ∈ V, (∑ T ∈ (N v).powerset, (1 + (2:ℝ) ^ (-(β * #T))) ^ k) ^ ((k : ℝ)⁻¹) :=
        soft_finner U V N k hk0 hN hdeg β
    _ ≤ (2:ℝ) ^ ((#U : ℝ) - (∑ v ∈ V, (#(N v) : ℝ)) / k) *
        ∏ v ∈ V, ((6:ℝ) ^ ((k : ℝ)⁻¹) * 2) := by
        gcongr with v hv
        rw [← hroot]; exact hloc v hv
    _ = (2:ℝ) ^ ((#U : ℝ) - (∑ v ∈ V, (#(N v) : ℝ)) / k) *
        ((6:ℝ) ^ ((#V : ℝ) / k) * (2:ℝ) ^ (#V : ℝ)) := by
        rw [prod_const, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast (2:ℝ)]
        congr 3; field_simp
    _ = _ := by
        rw [show (#U : ℝ) + #V - (∑ v ∈ V, (#(N v) : ℝ)) / k =
          ((#U : ℝ) - (∑ v ∈ V, (#(N v) : ℝ)) / k) + #V by ring,
          Real.rpow_add (by norm_num)]
        ring

end SoftEdge

