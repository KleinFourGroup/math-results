import Mathlib

/-!
# Homogeneous finite entropy at a binary split

For nonnegative masses a,b, bit(a,b) is (a+b) times Bernoulli entropy in nats.
For a finite vector x, potential(x) is its mass times the Shannon entropy of
the normalized symbol. The definitions give zero on a zero-mass node.
Splitting a vector into l+r decreases its symbol potential by exactly the
unconditioned bit entropy minus the sum of the symbol-conditioned bit entropies.
The decrease is nonnegative. Natural units avoid division at every node.
-/

open Finset Real
namespace SplitEntropy

noncomputable def xlog (x : ℝ) : ℝ := x * log x
noncomputable def bit (a b : ℝ) : ℝ := xlog (a + b) - xlog a - xlog b

variable {I : Type*} [Fintype I]
noncomputable def mass (x : I → ℝ) := ∑ i, x i
noncomputable def potential (x : I → ℝ) := xlog (mass x) - ∑ i, xlog (x i)

@[simp] theorem xlog_zero : xlog 0 = 0 := by simp [xlog]
@[simp] theorem bit_zero_left (x : ℝ) : bit 0 x = 0 := by simp [bit]
@[simp] theorem bit_zero_right (x : ℝ) : bit x 0 = 0 := by simp [bit]

theorem mass_nonneg {x : I → ℝ} (hx : ∀ i, 0 ≤ x i) : 0 ≤ mass x :=
  sum_nonneg fun i _ => hx i

theorem mass_add (x y : I → ℝ) : mass (x + y) = mass x + mass y := by
  simp [mass, sum_add_distrib]

private theorem le_mass (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) (i : I) : x i ≤ mass x :=
  single_le_sum (fun j (_ : j ∈ (univ : Finset I)) => hx j) (mem_univ i)

private theorem eq_zero_of_mass (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) (h : mass x = 0) (i : I) :
    x i = 0 := le_antisymm ((le_mass x hx i).trans h.le) (hx i)

private theorem xlog_le_log_total {x M : ℝ} (hx : 0 ≤ x) (h : x ≤ M) :
    xlog x ≤ x * log M := by
  rcases hx.eq_or_lt with he | hp
  · simp [← he]
  · exact mul_le_mul_of_nonneg_left (log_le_log hp h) hx

theorem potential_nonneg {x : I → ℝ} (hx : ∀ i, 0 ≤ x i) : 0 ≤ potential x := by
  have h := sum_le_sum fun i (_ : i ∈ (univ : Finset I)) =>
    xlog_le_log_total (hx i) (le_mass x hx i)
  rw [← sum_mul] at h
  exact sub_nonneg.mpr h

private lemma tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x * log y + x - y ≤ xlog x := by
  rcases hx.eq_or_lt with hzero | hp
  · rw [← hzero]; simp [hy.le]
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hy hp)) hx
  have cancel : x * (y / x - 1) = y - x := by field_simp
  rw [log_div hy.ne' hp.ne', cancel, mul_sub] at h
  unfold xlog
  linarith

theorem potential_le_log_card [Nonempty I] {x : I → ℝ} (hx : ∀ i, 0 ≤ x i) :
    potential x ≤ mass x * log (Fintype.card I) := by
  have hM := mass_nonneg hx
  rcases hM.eq_or_lt with hzero | hpos
  · have hz := eq_zero_of_mass x hx hzero.symm
    simp [potential, ← hzero, hz]
  have hN : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have ht := div_pos hpos hN
  have h := sum_le_sum (fun i (_ : i ∈ (univ : Finset I)) => tangent (hx i) ht)
  simp only [sum_sub_distrib, sum_add_distrib, ← sum_mul, sum_const, card_univ,
    nsmul_eq_mul, log_div hpos.ne' hN.ne'] at h
  change mass x * (log (mass x) - log (Fintype.card I)) + mass x -
    (Fintype.card I : ℝ) * (mass x / Fintype.card I) ≤ _ at h
  have cancel : (Fintype.card I : ℝ) * (mass x / Fintype.card I) = mass x := by field_simp
  rw [cancel] at h
  change mass x * log (mass x) - (∑ i, xlog (x i)) ≤ _
  linarith

theorem potential_le_cross {x p : I → ℝ} (hx : ∀ i, 0 ≤ x i) (hp : ∀ i, 0 < p i)
    (hs : (∑ i, p i) ≤ 1) :
    potential x ≤ -(∑ i, x i * log (p i)) := by
  rcases (mass_nonneg hx).eq_or_lt with hz | hM
  · simp [potential,← hz,eq_zero_of_mass x hx hz.symm]
  have h := sum_le_sum (s := univ) (fun i _ => tangent (hx i) (mul_pos hM (hp i)))
  simp_rw [log_mul hM.ne' (hp _).ne',mul_add] at h
  simp only [sum_sub_distrib,sum_add_distrib,← sum_mul,← mul_sum] at h
  change mass x*log (mass x) + (∑ i, x i*log (p i)) + mass x - mass x*(∑ i, p i) ≤ _ at h
  have le := mul_le_mul_of_nonneg_left hs hM.le
  unfold potential xlog
  change _ - (∑ i, xlog (x i)) ≤ _
  linarith only [h,le]

theorem bit_le_cross {a b p q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1) :
    bit a b ≤ -(a * log p + b * log q) := by
  rcases (add_nonneg ha hb).eq_or_lt with hzero | hpos
  · have haz : a = 0 := by linarith
    have hbz : b = 0 := by linarith
    simp [haz, hbz]
  have h1 := tangent ha (mul_pos hpos hp)
  have h2 := tangent hb (mul_pos hpos hq)
  rw [log_mul hpos.ne' hp.ne'] at h1
  rw [log_mul hpos.ne' hq.ne'] at h2
  unfold bit xlog at *
  nlinarith [congrArg (fun v : ℝ => (a + b) * v) hpq]

theorem bit_le_log_two {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    bit a b ≤ (a + b) * log 2 := by
  have h := bit_le_cross (p := 1 / 2) (q := 1 / 2) ha hb (by norm_num) (by norm_num) (by norm_num)
  rw [log_div one_ne_zero (by norm_num), log_one, zero_sub] at h
  linarith

/-- Conditioning a bit on a finite symbol can only decrease its entropy. -/
theorem grouped_bit (l r : I → ℝ) (hl : ∀ i, 0 ≤ l i) (hr : ∀ i, 0 ≤ r i) :
    (∑ i, bit (l i) (r i)) ≤ bit (mass l) (mass r) := by
  rcases (mass_nonneg hl).eq_or_lt with hz | hL
  · simp [← hz, eq_zero_of_mass l hl hz.symm]
  rcases (mass_nonneg hr).eq_or_lt with hz | hR
  · simp [← hz, eq_zero_of_mass r hr hz.symm]
  have hsum := add_pos hL hR
  have hpq : mass l / (mass l + mass r) + mass r / (mass l + mass r) = 1 := by
    rw [← add_div, div_self hsum.ne']
  calc
    _ ≤ ∑ i, -(l i * log (mass l / (mass l + mass r)) +
                r i * log (mass r / (mass l + mass r))) := by
      exact sum_le_sum fun i _ => bit_le_cross (hl i) (hr i) (div_pos hL hsum)
        (div_pos hR hsum) hpq
    _ = _ := by
      simp only [sum_neg_distrib, sum_add_distrib, ← sum_mul,
        log_div hL.ne' hsum.ne', log_div hR.ne' hsum.ne']
      unfold bit xlog mass
      ring

theorem potential_split (l r : I → ℝ) :
    potential (l + r) - potential l - potential r =
      bit (mass l) (mass r) - ∑ i, bit (l i) (r i) := by
  simp only [potential, mass_add, Pi.add_apply, bit, sum_sub_distrib]
  ring

end SplitEntropy

