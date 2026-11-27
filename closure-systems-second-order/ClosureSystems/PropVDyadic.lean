import ClosureSystems.PropV

/-!
# Proposition V on the paper's dyads, with explicit constants (C11)

`PropV.propV_finite` holds for any family of dyads that covers the long gaps. This file takes the dyads of
notes/one_log_blueprint.md and works out the arithmetic of C11. With `z₀ = 8w` and, for dyad `k`,
`w' = 2^k w`, heights counted from the bottom `lo` of the pool:

    t₁ = lo + 8w',  t₂ = min(lo + 16w' - 1, H),  b = lo + 4w',  s = w',  a₀ = lo + w',
    R = 3w',  Js = [w', 3w'],  μ = (8w')²/m,

for `k = 0, …, ⌊log₂((H - lo)/z₀)⌋`, with short-gap lengths `ℓ(a) = max(z₀, 16(a - lo))` and scale
`z(t) = 2^{⌊log₂((t - lo)/z₀)⌋} z₀`. Then `K ≤ 13`, `ρ ≤ 5/2`, and the bad-edge weight is at most
`Γ m / z(t)²` with `Γ = 1456/ε`, a constant that depends only on `ε` (W3).

* `cover`, `disjoint`, `zf_ok`, `weight_ok`, `dyad_ok`, `ell_ok`: the hypotheses of `propV_finite`.
* `dyadMain_le`: one dyad's decoupled part in explicit form.
* `propV_explicit`: Proposition V with explicit constants.
-/

open Finset
open scoped Nat

namespace PropVDyadic

open ChainModel PoolChain PivotPool DyadBound PropV

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ## The dyads -/

/-- The dyad index of a height: `⌊log₂((t - lo)/z₀)⌋`. -/
def kOf (lo z₀ t : ℕ) : ℕ := Nat.log 2 ((t - lo) / z₀)

/-- The dyadic scale `z(t) = 2^{k(t)} z₀`. -/
def zf (lo z₀ t : ℕ) : ℕ := 2 ^ kOf lo z₀ t * z₀

def T₁ (lo w k : ℕ) : ℕ := lo + 8 * (2 ^ k * w)
def T₂ (lo H w k : ℕ) : ℕ := min (lo + 16 * (2 ^ k * w) - 1) H
def Bk (lo w k : ℕ) : ℕ := lo + 4 * (2 ^ k * w)
def Sk (w k : ℕ) : ℕ := 2 ^ k * w
def A₀ (lo w k : ℕ) : ℕ := lo + 2 ^ k * w
def Rk (w k : ℕ) : ℕ := 3 * (2 ^ k * w)
def Jk (w k : ℕ) : Finset ℕ := Icc (2 ^ k * w) (3 * (2 ^ k * w))
noncomputable def Mu (m w k : ℕ) : ℝ := ((8 * (2 ^ k * w) : ℕ) : ℝ) ^ 2 / (m : ℝ)
def Dy (lo H w : ℕ) : Finset ℕ := range (Nat.log 2 ((H - lo) / (8 * w)) + 1)
def ell (lo z₀ a : ℕ) : ℕ := max z₀ (16 * (a - lo))

lemma kOf_spec {lo z₀ t : ℕ} (hz : 0 < z₀) (ht : z₀ ≤ t - lo) :
    2 ^ kOf lo z₀ t * z₀ ≤ t - lo ∧ t - lo < 2 ^ (kOf lo z₀ t + 1) * z₀ := by
  have hq0 : 0 < (t - lo) / z₀ := Nat.div_pos ht hz
  have h1 := Nat.pow_log_le_self 2 (Nat.pos_iff_ne_zero.mp hq0)
  have h2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ((t - lo) / z₀)
  unfold kOf
  constructor
  · calc 2 ^ Nat.log 2 ((t - lo) / z₀) * z₀ ≤ (t - lo) / z₀ * z₀ := Nat.mul_le_mul_right _ h1
      _ ≤ t - lo := Nat.div_mul_le_self _ _
  · have h3 : t - lo < ((t - lo) / z₀ + 1) * z₀ := by
      have e1 := Nat.div_add_mod (t - lo) z₀
      have e2 := Nat.mod_lt (t - lo) hz
      nlinarith
    calc t - lo < ((t - lo) / z₀ + 1) * z₀ := h3
      _ ≤ 2 ^ (Nat.log 2 ((t - lo) / z₀) + 1) * z₀ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt h2)

lemma kOf_eq {lo z₀ t k : ℕ} (hz : 0 < z₀) (h1 : 2 ^ k * z₀ ≤ t - lo)
    (h2 : t - lo < 2 ^ (k + 1) * z₀) : kOf lo z₀ t = k := by
  have hq1 : 2 ^ k ≤ (t - lo) / z₀ := (Nat.le_div_iff_mul_le hz).mpr h1
  have hq2 : (t - lo) / z₀ < 2 ^ (k + 1) := (Nat.div_lt_iff_lt_mul hz).mpr h2
  have hpos : (t - lo) / z₀ ≠ 0 := by
    have := Nat.one_le_two_pow (n := k); omega
  unfold kOf
  exact (Nat.log_eq_iff (Or.inr ⟨by norm_num, hpos⟩)).mpr ⟨hq1, hq2⟩

lemma kOf_small {lo z₀ t : ℕ} (ht : t - lo < z₀) : kOf lo z₀ t = 0 := by
  unfold kOf
  rw [Nat.div_eq_of_lt ht]
  simp

lemma zf_on_dyad {lo H w k t : ℕ} (hw : 1 ≤ w) (ht : t ∈ Icc (T₁ lo w k) (T₂ lo H w k)) :
    zf lo (8 * w) t = 8 * (2 ^ k * w) := by
  unfold zf
  obtain ⟨h1, h2⟩ := mem_Icc.mp ht
  unfold T₁ at h1; unfold T₂ at h2
  have h2' : t ≤ lo + 16 * (2 ^ k * w) - 1 := le_trans h2 (min_le_left _ _)
  have hpw : 0 < 2 ^ k * w := Nat.mul_pos (Nat.two_pow_pos k) (by omega)
  have hk : kOf lo (8 * w) t = k := by
    apply kOf_eq (by omega)
    · have : 2 ^ k * (8 * w) = 8 * (2 ^ k * w) := by ring
      omega
    · have : 2 ^ (k + 1) * (8 * w) = 16 * (2 ^ k * w) := by ring
      omega
  rw [hk]; ring

/-- **Covering (C3/C11).** Every long gap has its top in a dyad whose early range contains its bottom. -/
lemma cover {lo H w : ℕ} (hw : 1 ≤ w) :
    ∀ a t, lo ≤ a → a < t → t ≤ H → a + ell lo (8 * w) a < t →
      ∃ k ∈ Dy lo H w, T₁ lo w k ≤ t ∧ t ≤ T₂ lo H w k ∧ a ≤ A₀ lo w k := by
  intro a t hlo hat htH hlong
  have hz : 0 < 8 * w := by omega
  have hℓ1 : 8 * w ≤ ell lo (8 * w) a := le_max_left _ _
  have hℓ2 : 16 * (a - lo) ≤ ell lo (8 * w) a := le_max_right _ _
  have ht0 : 8 * w ≤ t - lo := by omega
  obtain ⟨hk1, hk2⟩ := kOf_spec (lo := lo) (t := t) hz ht0
  set k := kOf lo (8 * w) t with hk
  have e1 : 2 ^ k * (8 * w) = 8 * (2 ^ k * w) := by ring
  have e2 : 2 ^ (k + 1) * (8 * w) = 16 * (2 ^ k * w) := by ring
  refine ⟨k, ?_, ?_, ?_, ?_⟩
  · unfold Dy; rw [mem_range]
    have : k ≤ Nat.log 2 ((H - lo) / (8 * w)) :=
      Nat.log_mono_right (Nat.div_le_div_right (by omega))
    omega
  · unfold T₁; omega
  · unfold T₂; exact le_min (by omega) htH
  · unfold A₀
    by_contra hcon
    omega

/-- The dyads are disjoint. -/
lemma disjoint {lo H w : ℕ} (hw : 1 ≤ w) :
    ((Dy lo H w : Finset ℕ) : Set ℕ).PairwiseDisjoint (fun k => Icc (T₁ lo w k) (T₂ lo H w k)) := by
  intro k _ k' _ hne
  simp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro t ht ht'
  rw [mem_Icc] at ht ht'
  unfold T₁ T₂ at ht ht'
  have hA := min_le_left (lo + 16 * (2 ^ k * w) - 1) H
  have hB := min_le_left (lo + 16 * (2 ^ k' * w) - 1) H
  have hpw : 0 < 2 ^ k * w := Nat.mul_pos (Nat.two_pow_pos k) (by omega)
  have hpw' : 0 < 2 ^ k' * w := Nat.mul_pos (Nat.two_pow_pos k') (by omega)
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have hp : 2 ^ (k + 1) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) h
    have : 16 * (2 ^ k * w) ≤ 8 * (2 ^ k' * w) := by
      have := Nat.mul_le_mul_right w hp
      rw [pow_succ] at this
      nlinarith
    omega
  · have hp : 2 ^ (k' + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h
    have : 16 * (2 ^ k' * w) ≤ 8 * (2 ^ k * w) := by
      have := Nat.mul_le_mul_right w hp
      rw [pow_succ] at this
      nlinarith
    omega

/-- The scale `z(t)`: positive, and `t - lo ≤ 2 z(t)`. -/
lemma zf_ok {lo w : ℕ} (hw : 1 ≤ w) (t : ℕ) : 0 < zf lo (8 * w) t ∧ t - lo ≤ 2 * zf lo (8 * w) t := by
  have hz : 0 < 8 * w := by omega
  unfold zf
  refine ⟨Nat.mul_pos (Nat.two_pow_pos _) hz, ?_⟩
  by_cases ht : 8 * w ≤ t - lo
  · have := (kOf_spec (lo := lo) (t := t) hz ht).2
    rw [pow_succ] at this
    nlinarith
  · have := Nat.one_le_two_pow (n := kOf lo (8 * w) t)
    nlinarith

/-- `K ≤ 13` and `ρ ≤ 5/2` on dyad `k`. -/
lemma K_le {lo H w k : ℕ} (hw : 1 ≤ w) :
    ((T₂ lo H w k - Bk lo w k - 1 + Sk w k : ℕ) / (Sk w k : ℝ)) ≤ 13 := by
  have hs : (0:ℝ) < (Sk w k : ℝ) := by unfold Sk; positivity
  rw [div_le_iff₀ hs]
  have : T₂ lo H w k - Bk lo w k - 1 + Sk w k ≤ 13 * Sk w k := by
    unfold T₂ Bk Sk
    have := min_le_left (lo + 16 * (2 ^ k * w) - 1) H
    omega
  exact_mod_cast this

lemma card_Jk (w k : ℕ) : #(Jk w k) = 2 * (2 ^ k * w) + 1 := by
  unfold Jk; rw [Nat.card_Icc]; omega

lemma rho_le (w k : ℕ) : ((Rk w k + #(Jk w k) : ℝ) / #(Jk w k)) ≤ 5 / 2 := by
  rw [card_Jk]
  unfold Rk
  have hpos : (0:ℝ) < ((2 * (2 ^ k * w) + 1 : ℕ) : ℝ) := by positivity
  rw [div_le_iff₀ hpos]
  push_cast
  have : (0:ℝ) ≤ (2:ℝ) ^ k * w := by positivity
  nlinarith

/-- **The bad-edge weights (W3).** `dyadW ≤ (1456/ε) m / z(t)²` on dyad `k`. -/
lemma weight_ok {lo H w k t : ℕ} (hw : 1 ≤ w) (hm : 0 < Fintype.card α) {ε : ℝ} (hε : 0 < ε)
    (ht : t ∈ Icc (T₁ lo w k) (T₂ lo H w k)) :
    dyadW (Bk lo w k) (Sk w k) (Rk w k) (T₂ lo H w k) (Jk w k) (Mu (Fintype.card α) w k) ε ≤
      (1456 / ε) * ((Fintype.card α : ℝ) / (zf lo (8 * w) t : ℝ) ^ 2) := by
  rw [zf_on_dyad hw ht]
  unfold dyadW Mu
  have hK := K_le (lo := lo) (H := H) (w := w) (k := k) hw
  have hρ := rho_le w k
  have hK0 : (0:ℝ) ≤ ((T₂ lo H w k - Bk lo w k - 1 + Sk w k : ℕ) / (Sk w k : ℝ)) := by positivity
  have hρ0 : (0:ℝ) ≤ ((Rk w k + #(Jk w k) : ℝ) / #(Jk w k)) := by positivity
  set K := ((T₂ lo H w k - Bk lo w k - 1 + Sk w k : ℕ) / (Sk w k : ℝ))
  set ρ := ((Rk w k + #(Jk w k) : ℝ) / #(Jk w k))
  have hKρ : K * (ρ + 1) ≤ 91 / 2 := by nlinarith
  have hmR : (0:ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast hm
  set z : ℝ := ((8 * (2 ^ k * w) : ℕ) : ℝ) with hz
  have h8 : 0 < 8 * (2 ^ k * w) := Nat.mul_pos (by norm_num) (Nat.mul_pos (Nat.two_pow_pos k) (by omega))
  have hz0 : 0 < z := by rw [hz]; exact_mod_cast h8
  have hlhs : 2 * (16 / (ε * (z ^ 2 / (Fintype.card α : ℝ)))) * (K * (ρ + 1)) =
      (32 * (Fintype.card α : ℝ) / (ε * z ^ 2)) * (K * (ρ + 1)) := by
    field_simp
    ring
  rw [hlhs]
  have hc : 0 ≤ 32 * (Fintype.card α : ℝ) / (ε * z ^ 2) := by positivity
  calc (32 * (Fintype.card α : ℝ) / (ε * z ^ 2)) * (K * (ρ + 1))
      ≤ (32 * (Fintype.card α : ℝ) / (ε * z ^ 2)) * (91 / 2) := mul_le_mul_of_nonneg_left hKρ hc
    _ = (1456 / ε) * ((Fintype.card α : ℝ) / z ^ 2) := by field_simp; ring

/-- The dyad hypotheses of `propV_finite`. -/
lemma dyad_ok {lo H w G Ex k m : ℕ} (hw : 1 ≤ w) (hz₀ : 8 * w ≤ H - lo) (hG : G ≤ 4 * w)
    (hsmall : 2 * ((H - lo) + Ex) ≤ m - H) (hHm : H < m) (hk : k ∈ Dy lo H w) :
    Bk lo w k < T₁ lo w k ∧ T₁ lo w k ≤ T₂ lo H w k ∧ T₂ lo H w k ≤ H ∧ 3 ≤ T₁ lo w k - Bk lo w k ∧
      1 ≤ Sk w k ∧ Rk w k + A₀ lo w k ≤ Bk lo w k ∧ 2 * Bk lo w k ≤ T₁ lo w k + lo ∧
      2 * ((H - Bk lo w k) + Ex) ≤ m - Bk lo w k ∧ G ≤ T₁ lo w k - Bk lo w k ∧
      Jk w k ⊆ Icc (Sk w k) (Rk w k) ∧ (Jk w k).Nonempty ∧ 0 < Mu m w k := by
  have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hw' : w ≤ 2 ^ k * w := Nat.le_mul_of_pos_left w (by omega)
  have hkD : 2 ^ k * (8 * w) ≤ H - lo := by
    unfold Dy at hk; rw [mem_range] at hk
    have hq : (H - lo) / (8 * w) ≠ 0 := by
      have := Nat.div_pos hz₀ (by omega : 0 < 8 * w); omega
    have h1 : 2 ^ k ≤ 2 ^ Nat.log 2 ((H - lo) / (8 * w)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 := Nat.pow_log_le_self 2 hq
    have h3 : 2 ^ k ≤ (H - lo) / (8 * w) := h1.trans h2
    exact (Nat.le_div_iff_mul_le (by omega)).mp h3
  have e1 : 2 ^ k * (8 * w) = 8 * (2 ^ k * w) := by ring
  unfold Bk T₁ T₂ Sk Rk A₀ Jk Mu
  refine ⟨by omega, le_min (by omega) (by omega), min_le_right _ _, by omega, by omega, by omega, by omega,
    by omega, by omega, subset_refl _, ⟨2 ^ k * w, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩, ?_⟩
  have : 0 < 8 * (2 ^ k * w) := by omega
  have hm : (0:ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  positivity

/-- The short-gap lengths satisfy the hypotheses of `short_gaps`. -/
lemma ell_ok {lo H w m : ℕ} (hw : 1 ≤ w) (hz₀ : 8 * w ≤ H - lo) (hroom : 32 * (H - lo) ≤ m - H)
    (hHm : H < m) :
    ∀ a ∈ Icc lo H, 0 < ell lo (8 * w) a ∧ a + ell lo (8 * w) a ≤ m ∧ a + 2 ≤ m ∧
      2 * ell lo (8 * w) a ≤ m - a := by
  intro a ha
  obtain ⟨h1, h2⟩ := mem_Icc.mp ha
  have hle : ell lo (8 * w) a ≤ 16 * (H - lo) := by
    unfold ell; exact max_le (by omega) (by omega)
  have hpos : 0 < ell lo (8 * w) a := lt_of_lt_of_le (by omega) (le_max_left _ _)
  exact ⟨hpos, by omega, by omega, by omega⟩

/-! ## The terms, bounded -/

/-- The levels of a family partition it. -/
lemma sum_levels_le (C : Finset (Finset α)) (A : Finset ℕ) (g : Finset α → ℝ)
    (hg : ∀ u ∈ C, 0 ≤ g u) :
    ∑ a ∈ A, ∑ u ∈ C.filter (fun u => #u = a), g u ≤ ∑ u ∈ C, g u := by
  have hdisj : (A : Set ℕ).PairwiseDisjoint (fun a => C.filter (fun u => #u = a)) := by
    intro a _ a' _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro u hu hu'
    rw [mem_filter] at hu hu'
    exact hne (hu.2.symm.trans hu'.2)
  rw [← sum_biUnion hdisj]
  apply sum_le_sum_of_subset_of_nonneg
  · intro u hu; rw [mem_biUnion] at hu; obtain ⟨a, _, hu⟩ := hu; exact (mem_filter.mp hu).1
  · intro u hu _; exact hg u hu

/-- `#{X_a ∈ C} = Σ_{u ∈ C_a} #{X_a = u}`. -/
lemma live_fiber (C : Finset (Finset α)) {a : ℕ} (ha : a ≤ Fintype.card α) :
    (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a ∈ C)) : ℝ) =
      ∑ u ∈ C.filter (fun u => #u = a),
        (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a = u)) : ℝ) := by
  have hmaps : ∀ τ ∈ univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a ∈ C),
      pre τ a ∈ C.filter (fun u => #u = a) := by
    intro τ hτ; rw [mem_filter] at hτ ⊢; exact ⟨hτ.2, card_pre τ ha⟩
  rw [card_eq_sum_card_fiberwise hmaps]
  push_cast
  apply sum_congr rfl; intro u hu
  rw [mem_filter] at hu
  rw [filter_filter]
  congr 2
  apply filter_congr; intro τ _
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h ▸ hu.1, h⟩⟩

/-- All visits to live sites, `Σ_{u ∈ C} #{X_{|u|} = u}` (`m! Σ_t ρ_t`). -/
noncomputable def liveAll (C : Finset (Finset α)) : ℝ :=
  ∑ u ∈ C, (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ #u = u)) : ℝ)

/-- Mid exceptions weighted by visits. -/
noncomputable def midAll (C : Finset (Finset α)) (lab : Finset α → Option α) : ℝ :=
  ∑ u ∈ C, (#(midExc C lab u) : ℝ) *
    #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ #u = u))

/-- Bad upper edges weighted by visits (`m! E / C(m, ·)`). -/
noncomputable def badAll (C : Finset (Finset α)) (lab : Finset α → Option α) : ℝ :=
  ∑ u ∈ C, (#(badUp C lab u) : ℝ) *
    #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ #u = u))

lemma labSum_le (C : Finset (Finset α)) {lo H b : ℕ} (hC : ∀ u ∈ C, lo ≤ #u ∧ #u ≤ H)
    (hHm : H < Fintype.card α) :
    labSum C b ≤ ((b - lo : ℕ) : ℝ) / ((Fintype.card α - H : ℕ) : ℝ) * liveAll C := by
  unfold labSum liveAll
  rw [mul_sum]
  refine le_trans ?_ (sum_levels_le C (Finset.Icc (0:ℕ) b) (fun u => ((b - lo : ℕ) : ℝ) /
    ((Fintype.card α - H : ℕ) : ℝ) * #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ #u = u)))
    (fun u _ => by positivity))
  apply sum_le_sum; intro a _; apply sum_le_sum; intro u hu
  rw [mem_filter] at hu
  obtain ⟨hlo, hH⟩ := hC u hu.1
  simp only [hu.2]
  rw [hu.2] at hlo hH
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply div_le_div₀ (Nat.cast_nonneg _)
  · exact_mod_cast (show b - a ≤ b - lo by omega)
  · have : 0 < Fintype.card α - H := by omega
    exact_mod_cast this
  · exact_mod_cast (show Fintype.card α - H ≤ Fintype.card α - a by omega)

lemma midSum_le (C : Finset (Finset α)) (lab : Finset α → Option α) {lo H b : ℕ}
    (hC : ∀ u ∈ C, lo ≤ #u ∧ #u ≤ H) (hHm : H + 2 ≤ Fintype.card α) :
    midSum C lab b ≤ ((b - lo : ℕ) : ℝ) ^ 2 / (((Fintype.card α - H).descFactorial 2 : ℕ) : ℝ) *
      midAll C lab := by
  unfold midSum midAll
  rw [mul_sum]
  refine le_trans ?_ (sum_levels_le C (Finset.Icc (0:ℕ) b) (fun u => ((b - lo : ℕ) : ℝ) ^ 2 /
    (((Fintype.card α - H).descFactorial 2 : ℕ) : ℝ) * ((#(midExc C lab u) : ℝ) *
      #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ #u = u)))) (fun u _ => by positivity))
  apply sum_le_sum; intro a _; apply sum_le_sum; intro u hu
  rw [mem_filter] at hu
  obtain ⟨hlo, hH⟩ := hC u hu.1
  simp only [hu.2]
  rw [hu.2] at hlo hH
  have hD : (0:ℝ) < (((Fintype.card α - H).descFactorial 2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (by omega)
  have h1 : (((b - a).descFactorial 2 : ℕ) : ℝ) ≤ ((b - lo : ℕ) : ℝ) ^ 2 := by
    have := Nat.descFactorial_le_pow (b - a) 2
    have h2 : (b - a) ^ 2 ≤ (b - lo) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    exact_mod_cast this.trans h2
  have h3 : (((Fintype.card α - H).descFactorial 2 : ℕ) : ℝ) ≤
      (((Fintype.card α - a).descFactorial 2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.descFactorial_le 2 (by omega)
  have h4 : (((b - a).descFactorial 2 : ℕ) : ℝ) / (((Fintype.card α - a).descFactorial 2 : ℕ) : ℝ) ≤
      ((b - lo : ℕ) : ℝ) ^ 2 / (((Fintype.card α - H).descFactorial 2 : ℕ) : ℝ) :=
    div_le_div₀ (by positivity) h1 hD h3
  have hM : (0:ℝ) ≤ (#(midExc C lab u) : ℝ) := Nat.cast_nonneg _
  have hP : (0:ℝ) ≤ (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a = u)) : ℝ) :=
    Nat.cast_nonneg _
  calc (#(midExc C lab u) : ℝ) * ((((b - a).descFactorial 2 : ℕ) : ℝ) /
        (((Fintype.card α - a).descFactorial 2 : ℕ) : ℝ)) *
        #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a = u))
      ≤ (#(midExc C lab u) : ℝ) * (((b - lo : ℕ) : ℝ) ^ 2 /
        (((Fintype.card α - H).descFactorial 2 : ℕ) : ℝ)) *
        #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a = u)) := by gcongr
    _ = _ := by ring

lemma edgeSum_le (C : Finset (Finset α)) (lab : Finset α → Option α) {H : ℕ}
    (hC : ∀ u ∈ C, #u ≤ H) (hHm : H + 2 ≤ Fintype.card α) {r : ℝ} (hr : r < 1) :
    edgeSum C lab r ≤ 4 * (Fintype.card α : ℝ) / (((Fintype.card α - H).descFactorial 2 : ℕ) : ℝ) /
      (1 - r) * badAll C lab := by
  unfold edgeSum badAll
  rw [mul_sum]
  apply sum_le_sum; intro u hu
  rw [sum_const, nsmul_eq_mul]
  have hD : (0:ℝ) < (((Fintype.card α - H).descFactorial 2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (by omega)
  have h3 : (((Fintype.card α - H).descFactorial 2 : ℕ) : ℝ) ≤
      (((Fintype.card α - #u).descFactorial 2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.descFactorial_le 2 (by have := hC u hu; omega)
  have h1r : 0 < 1 - r := by linarith
  have h4 : 4 * (Fintype.card α : ℝ) / (((Fintype.card α - #u).descFactorial 2 : ℕ) : ℝ) / (1 - r) ≤
      4 * (Fintype.card α : ℝ) / (((Fintype.card α - H).descFactorial 2 : ℕ) : ℝ) / (1 - r) := by
    apply div_le_div_of_nonneg_right _ h1r.le
    exact div_le_div_of_nonneg_left (by positivity) hD h3
  have hP : (0:ℝ) ≤ (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ #u = u)) : ℝ) :=
    Nat.cast_nonneg _
  have hB : (0:ℝ) ≤ (#(badUp C lab u) : ℝ) := Nat.cast_nonneg _
  calc (#(badUp C lab u) : ℝ) * ((#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ #u = u)) : ℝ) *
        (4 * (Fintype.card α : ℝ) / (((Fintype.card α - #u).descFactorial 2 : ℕ) : ℝ) / (1 - r)))
      ≤ (#(badUp C lab u) : ℝ) * ((#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ #u = u)) : ℝ) *
        (4 * (Fintype.card α : ℝ) / (((Fintype.card α - H).descFactorial 2 : ℕ) : ℝ) / (1 - r))) := by
        gcongr
    _ = _ := by ring

lemma shortSum_le (C : Finset (Finset α)) (lab : Finset α → Option α) {lo H : ℕ} (ℓ : ℕ → ℕ)
    (hC : ∀ u ∈ C, lo ≤ #u ∧ #u ≤ H) (hHm : H + 2 ≤ Fintype.card α) :
    shortSum C lab lo H ℓ ≤
      ∑ a ∈ Icc lo H, ((ℓ a : ℕ) : ℝ) / ((Fintype.card α - H : ℕ) : ℝ) *
          #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a ∈ C)) +
        1 / ((Fintype.card α - H : ℕ) : ℝ) * badAll C lab +
        2 / (((Fintype.card α - H).descFactorial 2 : ℕ) : ℝ) * midAll C lab := by
  have hMH : (0:ℝ) < ((Fintype.card α - H : ℕ) : ℝ) := by
    have : 0 < Fintype.card α - H := by omega
    exact_mod_cast this
  have hD : (0:ℝ) < (((Fintype.card α - H).descFactorial 2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (by omega)
  unfold shortSum
  -- termwise
  have hterm : ∀ a ∈ Icc lo H, ∀ u ∈ C.filter (fun u => #u = a),
      (((ℓ a : ℕ) : ℝ) / ((Fintype.card α - a : ℕ) : ℝ) +
        (#(badUp C lab u) : ℝ) / ((Fintype.card α - a : ℕ) : ℝ) +
        (#(midExc C lab u) : ℝ) / (((Fintype.card α - a).choose 2 : ℕ) : ℝ)) *
        #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a = u)) ≤
      ((ℓ a : ℕ) : ℝ) / ((Fintype.card α - H : ℕ) : ℝ) *
          #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a = u)) +
        (1 / ((Fintype.card α - H : ℕ) : ℝ) * ((#(badUp C lab u) : ℝ) *
          #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ #u = u))) +
        2 / (((Fintype.card α - H).descFactorial 2 : ℕ) : ℝ) * ((#(midExc C lab u) : ℝ) *
          #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ #u = u)))) := by
    intro a ha u hu
    rw [mem_filter] at hu
    obtain ⟨hlo, hH⟩ := hC u hu.1
    rw [hu.2] at hlo hH ⊢
    have hma : ((Fintype.card α - H : ℕ) : ℝ) ≤ ((Fintype.card α - a : ℕ) : ℝ) := by
      exact_mod_cast (show Fintype.card α - H ≤ Fintype.card α - a by omega)
    have hch : (((Fintype.card α - H).descFactorial 2 : ℕ) : ℝ) ≤
        2 * (((Fintype.card α - a).choose 2 : ℕ) : ℝ) := by
      have e : (Fintype.card α - a).descFactorial 2 = 2 * (Fintype.card α - a).choose 2 := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]; rfl
      have := Nat.descFactorial_le 2 (show Fintype.card α - H ≤ Fintype.card α - a by omega)
      rw [e] at this
      exact_mod_cast this
    have hc0 : (0:ℝ) < (((Fintype.card α - a).choose 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have i1 : ((ℓ a : ℕ) : ℝ) / ((Fintype.card α - a : ℕ) : ℝ) ≤
        ((ℓ a : ℕ) : ℝ) / ((Fintype.card α - H : ℕ) : ℝ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) hMH hma
    have i2 : (#(badUp C lab u) : ℝ) / ((Fintype.card α - a : ℕ) : ℝ) ≤
        1 / ((Fintype.card α - H : ℕ) : ℝ) * (#(badUp C lab u) : ℝ) := by
      rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hMH hma
    have i3 : (#(midExc C lab u) : ℝ) / (((Fintype.card α - a).choose 2 : ℕ) : ℝ) ≤
        2 / (((Fintype.card α - H).descFactorial 2 : ℕ) : ℝ) * (#(midExc C lab u) : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hc0 hD]
      have hM : (0:ℝ) ≤ (#(midExc C lab u) : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hP : (0:ℝ) ≤ (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a = u)) : ℝ) :=
      Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_right (add_le_add (add_le_add i1 i2) i3) hP
    linarith
  calc ∑ a ∈ Icc lo H, ∑ u ∈ C.filter (fun u => #u = a),
        (((ℓ a : ℕ) : ℝ) / ((Fintype.card α - a : ℕ) : ℝ) +
          (#(badUp C lab u) : ℝ) / ((Fintype.card α - a : ℕ) : ℝ) +
          (#(midExc C lab u) : ℝ) / (((Fintype.card α - a).choose 2 : ℕ) : ℝ)) *
        #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a = u))
      ≤ ∑ a ∈ Icc lo H, ∑ u ∈ C.filter (fun u => #u = a),
          (((ℓ a : ℕ) : ℝ) / ((Fintype.card α - H : ℕ) : ℝ) *
            #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a = u)) +
          (1 / ((Fintype.card α - H : ℕ) : ℝ) * ((#(badUp C lab u) : ℝ) *
            #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ #u = u))) +
          2 / (((Fintype.card α - H).descFactorial 2 : ℕ) : ℝ) * ((#(midExc C lab u) : ℝ) *
            #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ #u = u))))) :=
        sum_le_sum (fun a ha => sum_le_sum (fun u hu => hterm a ha u hu))
    _ = ∑ a ∈ Icc lo H, ((ℓ a : ℕ) : ℝ) / ((Fintype.card α - H : ℕ) : ℝ) *
          #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a ∈ C)) +
        ∑ a ∈ Icc lo H, ∑ u ∈ C.filter (fun u => #u = a),
          (1 / ((Fintype.card α - H : ℕ) : ℝ) * ((#(badUp C lab u) : ℝ) *
            #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ #u = u))) +
          2 / (((Fintype.card α - H).descFactorial 2 : ℕ) : ℝ) * ((#(midExc C lab u) : ℝ) *
            #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ #u = u)))) := by
        rw [← sum_add_distrib]
        apply sum_congr rfl; intro a ha
        rw [sum_add_distrib, ← mul_sum, live_fiber C (by have := (mem_Icc.mp ha).2; omega)]
    _ ≤ _ := by
        have hle := sum_levels_le C (Icc lo H) (fun u =>
          1 / ((Fintype.card α - H : ℕ) : ℝ) * ((#(badUp C lab u) : ℝ) *
            #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ #u = u))) +
          2 / (((Fintype.card α - H).descFactorial 2 : ℕ) : ℝ) * ((#(midExc C lab u) : ℝ) *
            #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ #u = u))))
          (fun u _ => by positivity)
        rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hle
        unfold badAll midAll
        linarith

/-! ## One dyad, explicit -/

lemma Sk_pos {w k : ℕ} (hw : 1 ≤ w) : (1:ℝ) ≤ (Sk w k : ℝ) := by
  unfold Sk
  have : 1 ≤ 2 ^ k * w := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by positivity) (by omega))
  exact_mod_cast this

/-- **One dyad of the paper, explicit.** With `w' = 2^k w`, `M = m - H` and `D = (m-H)(m-H-1)`:

    dyadMain(k) ≤ 2 Σ_{t ∈ dyad} (8(t-lo)/lo + ε(t-lo)²/m) #{X_t live}
      + (1/(ε(1-r))) (390 m/M · N₀/w' + 780 m/M² · liveAll + 4368 m/(M D) · midAll · w' + 6696 m/M² · m!). -/
lemma dyadMain_le (C : Finset (Finset α)) (lab : Finset α → Option α) {lo H w k : ℕ} (hw : 1 ≤ w)
    (hlo : 0 < lo) (hC : ∀ u ∈ C, lo ≤ #u ∧ #u ≤ H) (hHm : H + 2 ≤ Fintype.card α)
    (hBH : Bk lo w k ≤ H) {r ε : ℝ} (hr : r < 1) (hε : 0 < ε) :
    dyadMain C lab H (Bk lo w k) (Sk w k) (Rk w k) (T₁ lo w k) (T₂ lo H w k) (Jk w k) r
        (Mu (Fintype.card α) w k) ε ≤
      2 * ∑ t ∈ Icc (T₁ lo w k) (T₂ lo H w k), (8 * (((t - lo : ℕ) : ℝ) / (lo : ℝ)) +
          ε * (((t - lo : ℕ) : ℝ) ^ 2 / (Fintype.card α : ℝ))) *
          #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t ∈ C)) +
        1 / (ε * (1 - r)) *
          (390 * (Fintype.card α : ℝ) / ((Fintype.card α - H : ℕ) : ℝ) * noLive C H * (1 / (Sk w k : ℝ)) +
           780 * (Fintype.card α : ℝ) / ((Fintype.card α - H : ℕ) : ℝ) ^ 2 * liveAll C +
           4368 * (Fintype.card α : ℝ) / (((Fintype.card α - H : ℕ) : ℝ) *
              (((Fintype.card α - H).descFactorial 2 : ℕ) : ℝ)) * midAll C lab * (Sk w k : ℝ) +
           6696 * (Fintype.card α : ℝ) / ((Fintype.card α - H : ℕ) : ℝ) ^ 2 * ((Fintype.card α)! : ℝ)) := by
  have hm : (0:ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast (show 0 < Fintype.card α by omega)
  have hMH : (0:ℝ) < ((Fintype.card α - H : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < Fintype.card α - H by omega)
  have hD : (0:ℝ) < (((Fintype.card α - H).descFactorial 2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (by omega)
  have hw1 := Sk_pos (k := k) hw
  have h1r : 0 < 1 - r := by linarith
  -- the first sum
  have hS : ∑ t ∈ Icc (T₁ lo w k) (T₂ lo H w k), (8 * ((t - Bk lo w k : ℕ) / (t : ℝ)) +
        ε * Mu (Fintype.card α) w k) * #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t ∈ C)) ≤
      ∑ t ∈ Icc (T₁ lo w k) (T₂ lo H w k), (8 * (((t - lo : ℕ) : ℝ) / (lo : ℝ)) +
          ε * (((t - lo : ℕ) : ℝ) ^ 2 / (Fintype.card α : ℝ))) *
          #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t ∈ C)) := by
    apply sum_le_sum; intro t ht
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    obtain ⟨h1, _⟩ := mem_Icc.mp ht
    unfold T₁ at h1
    have a1 : ((t - Bk lo w k : ℕ) : ℝ) / (t : ℝ) ≤ ((t - lo : ℕ) : ℝ) / (lo : ℝ) :=
      div_le_div₀ (Nat.cast_nonneg _) (by exact_mod_cast (show t - Bk lo w k ≤ t - lo by unfold Bk; omega))
        (by exact_mod_cast hlo) (by exact_mod_cast (show lo ≤ t by omega))
    have a2 : Mu (Fintype.card α) w k ≤ ((t - lo : ℕ) : ℝ) ^ 2 / (Fintype.card α : ℝ) := by
      unfold Mu
      apply div_le_div_of_nonneg_right _ hm.le
      have : 8 * (2 ^ k * w) ≤ t - lo := by omega
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast this) 2
    nlinarith
  -- the constants
  have hK := K_le (lo := lo) (H := H) (w := w) (k := k) hw
  have hK0 : (0:ℝ) ≤ ((T₂ lo H w k - Bk lo w k - 1 + Sk w k : ℕ) / (Sk w k : ℝ)) := by positivity
  have hρ := rho_le w k
  have hρ0 : (0:ℝ) ≤ ((Rk w k + #(Jk w k) : ℝ) / #(Jk w k)) := by positivity
  have hx : ((T₂ lo H w k - Bk lo w k : ℕ) : ℝ) / ((Fintype.card α - Bk lo w k : ℕ) : ℝ) ≤
      12 * (Sk w k : ℝ) / ((Fintype.card α - H : ℕ) : ℝ) := by
    apply div_le_div₀ (by positivity)
    · have : T₂ lo H w k - Bk lo w k ≤ 12 * Sk w k := by
        unfold T₂ Bk Sk; have := min_le_left (lo + 16 * (2 ^ k * w) - 1) H; omega
      exact_mod_cast this
    · exact hMH
    · exact_mod_cast (show Fintype.card α - H ≤ Fintype.card α - Bk lo w k by omega)
  have hx0 : (0:ℝ) ≤ ((T₂ lo H w k - Bk lo w k : ℕ) : ℝ) / ((Fintype.card α - Bk lo w k : ℕ) : ℝ) := by
    positivity
  have hBlo : ((Bk lo w k - lo : ℕ) : ℝ) = 4 * (Sk w k : ℝ) := by
    rw [show Bk lo w k - lo = 4 * Sk w k by unfold Bk Sk; omega]; push_cast; ring
  have hlab := labSum_le C (b := Bk lo w k) hC (by omega)
  have hmid := midSum_le C lab (b := Bk lo w k) hC hHm
  rw [hBlo] at hlab hmid
  have hMu : 16 / (ε * Mu (Fintype.card α) w k) = (Fintype.card α : ℝ) / (4 * ε * (Sk w k : ℝ) ^ 2) := by
    unfold Mu Sk; push_cast; field_simp; ring
  have hN0 : (0:ℝ) ≤ noLive C H := by unfold noLive; positivity
  have hLab0 : (0:ℝ) ≤ labSum C (Bk lo w k) := by unfold labSum; positivity
  have hMid0 : (0:ℝ) ≤ midSum C lab (Bk lo w k) := by unfold midSum; positivity
  have hLA0 : (0:ℝ) ≤ liveAll C := by unfold liveAll; positivity
  have hMA0 : (0:ℝ) ≤ midAll C lab := by unfold midAll; positivity
  have hF0 : (0:ℝ) ≤ ((Fintype.card α)! : ℝ) := Nat.cast_nonneg _
  unfold dyadMain
  rw [hMu]
  set K := ((T₂ lo H w k - Bk lo w k - 1 + Sk w k : ℕ) / (Sk w k : ℝ)) with hKdef
  set ρ := ((Rk w k + #(Jk w k) : ℝ) / #(Jk w k)) with hρdef
  set x := ((T₂ lo H w k - Bk lo w k : ℕ) : ℝ) / ((Fintype.card α - Bk lo w k : ℕ) : ℝ) with hxdef
  set X := 12 * (Sk w k : ℝ) / ((Fintype.card α - H : ℕ) : ℝ) with hXdef
  set M := ((Fintype.card α - H : ℕ) : ℝ) with hM
  set D := (((Fintype.card α - H).descFactorial 2 : ℕ) : ℝ) with hDdef
  set W := (Sk w k : ℝ) with hW
  set c := (Fintype.card α : ℝ) / (4 * ε * W ^ 2) with hc
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hX0 : 0 ≤ X := le_trans hx0 hx
  have b1 : ρ * (2 * noLive C H) + ρ * labSum C (Bk lo w k) + (ρ + 1) * midSum C lab (Bk lo w k) ≤
      5 / 2 * (2 * noLive C H) + 5 / 2 * (4 * W / M * liveAll C) +
        7 / 2 * ((4 * W) ^ 2 / D * midAll C lab) := by
    have e1 : ρ * (2 * noLive C H) ≤ 5 / 2 * (2 * noLive C H) :=
      mul_le_mul_of_nonneg_right hρ (by linarith)
    have e2 : ρ * labSum C (Bk lo w k) ≤ 5 / 2 * (4 * W / M * liveAll C) :=
      mul_le_mul hρ hlab hLab0 (by norm_num)
    have e3 : (ρ + 1) * midSum C lab (Bk lo w k) ≤ 7 / 2 * ((4 * W) ^ 2 / D * midAll C lab) :=
      mul_le_mul (by linarith) hmid hMid0 (by norm_num)
    linarith
  have hin0 : 0 ≤ ρ * (2 * noLive C H) + ρ * labSum C (Bk lo w k) + (ρ + 1) * midSum C lab (Bk lo w k) := by
    have := mul_nonneg hρ0 hN0
    have := mul_nonneg hρ0 hLab0
    have := mul_nonneg (by linarith : 0 ≤ ρ + 1) hMid0
    linarith
  have b2 : K * (x / (1 - r)) ≤ 13 * (X / (1 - r)) :=
    mul_le_mul hK (div_le_div_of_nonneg_right hx h1r.le) (div_nonneg hx0 h1r.le) (by norm_num)
  have b3 : K * (x / (1 - r)) * (ρ * (2 * noLive C H) + ρ * labSum C (Bk lo w k) +
        (ρ + 1) * midSum C lab (Bk lo w k)) ≤
      13 * (X / (1 - r)) * (5 / 2 * (2 * noLive C H) + 5 / 2 * (4 * W / M * liveAll C) +
        7 / 2 * ((4 * W) ^ 2 / D * midAll C lab)) :=
    mul_le_mul b2 b1 hin0 (by positivity)
  have b4 : K * (ρ + 1) + 1 ≤ 93 / 2 := by nlinarith
  have b5 : 2 * x ^ 2 / (1 - r) ≤ 2 * X ^ 2 / (1 - r) := by
    apply div_le_div_of_nonneg_right _ h1r.le
    have := pow_le_pow_left₀ hx0 hx 2
    linarith
  have b6 : (K * (ρ + 1) + 1) * (2 * x ^ 2 / (1 - r)) * ((Fintype.card α)! : ℝ) ≤
      93 / 2 * (2 * X ^ 2 / (1 - r)) * ((Fintype.card α)! : ℝ) := by
    apply mul_le_mul_of_nonneg_right _ hF0
    exact mul_le_mul b4 b5 (by positivity) (by norm_num)
  have b7 := mul_le_mul_of_nonneg_left (add_le_add b3 b6) (by linarith : (0:ℝ) ≤ 2 * c)
  have heq : 2 * c * (13 * (X / (1 - r)) * (5 / 2 * (2 * noLive C H) + 5 / 2 * (4 * W / M * liveAll C) +
        7 / 2 * ((4 * W) ^ 2 / D * midAll C lab)) +
        93 / 2 * (2 * X ^ 2 / (1 - r)) * ((Fintype.card α)! : ℝ)) =
      1 / (ε * (1 - r)) *
        (390 * (Fintype.card α : ℝ) / M * noLive C H * (1 / W) +
         780 * (Fintype.card α : ℝ) / M ^ 2 * liveAll C +
         4368 * (Fintype.card α : ℝ) / (M * D) * midAll C lab * W +
         6696 * (Fintype.card α : ℝ) / M ^ 2 * ((Fintype.card α)! : ℝ)) := by
    rw [hc, hXdef]
    field_simp
    ring
  have hfin : 2 * c * (K * (x / (1 - r)) * (ρ * (2 * noLive C H) + ρ * labSum C (Bk lo w k) +
        (ρ + 1) * midSum C lab (Bk lo w k)) +
      (K * (ρ + 1) + 1) * (2 * x ^ 2 / (1 - r)) * ((Fintype.card α)! : ℝ)) ≤
      1 / (ε * (1 - r)) *
        (390 * (Fintype.card α : ℝ) / M * noLive C H * (1 / W) +
         780 * (Fintype.card α : ℝ) / M ^ 2 * liveAll C +
         4368 * (Fintype.card α : ℝ) / (M * D) * midAll C lab * W +
         6696 * (Fintype.card α : ℝ) / M ^ 2 * ((Fintype.card α)! : ℝ)) := by
    rw [← heq]; linarith [b7]
  have := mul_le_mul_of_nonneg_left hS (by norm_num : (0:ℝ) ≤ 2)
  linarith [hfin]

/-! ## Summing the dyads (C11) -/

lemma noLive_nonneg (C : Finset (Finset α)) (H : ℕ) : 0 ≤ noLive C H := by unfold noLive; positivity

lemma midAll_nonneg (C : Finset (Finset α)) (lab : Finset α → Option α) : 0 ≤ midAll C lab := by
  unfold midAll; positivity

lemma dy_top {lo H w : ℕ} (hw : 1 ≤ w) (hz₀ : 8 * w ≤ H - lo) :
    2 ^ Nat.log 2 ((H - lo) / (8 * w)) * (8 * w) ≤ H - lo := by
  have hq : (H - lo) / (8 * w) ≠ 0 := by
    have := Nat.div_pos hz₀ (by omega : 0 < 8 * w); omega
  exact (Nat.le_div_iff_mul_le (by omega)).mp (Nat.pow_log_le_self 2 hq)

/-- `Σ_k 1/w'_k ≤ 2/w`: the `p₀` terms of the dyads sum to `O(1/z₀)`. -/
lemma sum_inv_Sk {lo H w : ℕ} (hw : 1 ≤ w) :
    ∑ k ∈ Dy lo H w, (1 / (Sk w k : ℝ)) ≤ 2 / (w : ℝ) := by
  unfold Dy Sk
  have hw0 : (0:ℝ) < (w:ℝ) := by exact_mod_cast (show 0 < w by omega)
  have h : ∀ k : ℕ, (1 / ((2 ^ k * w : ℕ) : ℝ)) = (1 / (w:ℝ)) * (1 / 2 : ℝ) ^ k := by
    intro k; push_cast; rw [div_pow, one_pow]; field_simp
  simp only [h, ← mul_sum]
  calc 1 / (w:ℝ) * ∑ i ∈ range (Nat.log 2 ((H - lo) / (8 * w)) + 1), (1 / 2 : ℝ) ^ i
      ≤ 1 / (w:ℝ) * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le _) (by positivity)
    _ = 2 / (w:ℝ) := by ring

/-- `Σ_k w'_k ≤ (H - lo)/4`: the mid-exception terms sum to `O(L)`. -/
lemma sum_Sk {lo H w : ℕ} (hw : 1 ≤ w) (hz₀ : 8 * w ≤ H - lo) :
    ∑ k ∈ Dy lo H w, (Sk w k : ℝ) ≤ ((H - lo : ℕ) : ℝ) / 4 := by
  have htop := dy_top hw hz₀
  have hnat : 4 * ∑ k ∈ Dy lo H w, Sk w k ≤ H - lo := by
    unfold Dy Sk
    rw [← sum_mul, Nat.geomSum_eq (le_refl 2)]
    simp only [Nat.add_one_sub_one, Nat.div_one]
    have h1 : 2 ^ (Nat.log 2 ((H - lo) / (8 * w)) + 1) - 1 ≤ 2 ^ (Nat.log 2 ((H - lo) / (8 * w)) + 1) :=
      Nat.sub_le _ _
    have h2 : 4 * (2 ^ (Nat.log 2 ((H - lo) / (8 * w)) + 1) * w) =
        2 ^ Nat.log 2 ((H - lo) / (8 * w)) * (8 * w) := by ring
    calc 4 * ((2 ^ (Nat.log 2 ((H - lo) / (8 * w)) + 1) - 1) * w)
        ≤ 4 * (2 ^ (Nat.log 2 ((H - lo) / (8 * w)) + 1) * w) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h1)
      _ ≤ H - lo := by rw [h2]; exact htop
  have : (4 : ℝ) * ∑ k ∈ Dy lo H w, (Sk w k : ℝ) ≤ ((H - lo : ℕ) : ℝ) := by exact_mod_cast hnat
  linarith

/-- The dyads lie inside `[lo, H]`. -/
lemma sum_dyads_le {lo H w : ℕ} (hw : 1 ≤ w) (f : ℕ → ℝ) (hf : ∀ t, 0 ≤ f t) :
    ∑ k ∈ Dy lo H w, ∑ t ∈ Icc (T₁ lo w k) (T₂ lo H w k), f t ≤ ∑ t ∈ Icc lo H, f t := by
  rw [← sum_biUnion (disjoint hw)]
  apply sum_le_sum_of_subset_of_nonneg
  · intro t ht
    rw [mem_biUnion] at ht
    obtain ⟨k, _, ht⟩ := ht
    rw [mem_Icc] at ht ⊢
    unfold T₁ T₂ at ht
    have := min_le_right (lo + 16 * (2 ^ k * w) - 1) H
    omega
  · intro t _ _; exact hf t

/-- **Proposition V with explicit constants.** For a pool `C` on sizes `[lo, H]` with `z₀ = 8w`, labels outside
their sites, far protection at distance `G ≤ z₀/2`, at most `Ex` exceptions per site and return chance at
most `r < 1`, if `2((H - lo) + Ex) ≤ m - H` and `32(H - lo) ≤ m - H`, then, over the `m!` orderings, with
`M = m - H`, `D = M(M - 1)`, `ℓ(a) = max(z₀, 16(a - lo))` and `L = ⌊log₂((H - lo)/z₀)⌋`:

    Σ_τ N_gap(τ) ≤ Σ_a ℓ(a)/M · #{X_a live} + badAll/M + 2 midAll/D
      + 2 Σ_t (8(t - lo)/lo + ε(t - lo)²/m) #{X_t live}
      + (1/(ε(1-r))) (780 m/(M w) · #{no live height} + (L+1) · 780 m/M² · liveAll
                       + 1092 (H - lo) m/(M D) · midAll + (L+1) · 6696 m/M² · m!)
      + (1456/ε) · 4m/(D(1-r)) · badAll.

Divided by `m!`, `#{X_t live}/m! = ρ_t`, `#{no live height}/m! = p₀`, `liveAll/m! = Σ_t ρ_t`,
`midAll/m! ≤ D₂ Σ_t ρ_t` and `badAll/m! = Σ_{u ⊂ q bad} P(X visits u)`. The constant in front of `badAll` depends
only on `ε` and `r`; this is the order of constants of the blueprint (W3). -/
theorem propV_explicit (C : Finset (Finset α)) (lab : Finset α → Option α) {lo H w G Ex : ℕ}
    (hw : 1 ≤ w) (hlo : 0 < lo) (hz₀ : 8 * w ≤ H - lo) (hG : G ≤ 4 * w)
    (hsmall : 2 * ((H - lo) + Ex) ≤ Fintype.card α - H) (hroom : 32 * (H - lo) ≤ Fintype.card α - H)
    (hHm : H < Fintype.card α)
    (hC : ∀ u ∈ C, lo ≤ #u ∧ #u ≤ H)
    (hlab : ∀ u ∈ C, ∀ y, lab u = some y → y ∉ u)
    (hP1 : ∀ u ∈ C, ∀ q ∈ C, u ⊆ q → #u + G ≤ #q → ∃ y, lab u = some y ∧ y ∈ q)
    (hExc : ∀ u ∈ C, #(exc C lab u) ≤ Ex)
    {r : ℝ} (hr : r < 1)
    (hret : ∀ u ∈ C,
      (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
          pre τ #u = u ∧ ∃ i ∈ Ioc #u H, pre τ i ∈ C)) : ℝ) ≤
        r * #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ #u = u)))
    {ε : ℝ} (hε : 0 < ε) :
    ∑ τ : α ≃ Fin (Fintype.card α), ((#((Icc lo H).filter (fun i => pre τ i ∈ C)) - 1 : ℕ) : ℝ) ≤
      (∑ a ∈ Icc lo H, ((ell lo (8 * w) a : ℕ) : ℝ) / ((Fintype.card α - H : ℕ) : ℝ) *
          #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a ∈ C)) +
        1 / ((Fintype.card α - H : ℕ) : ℝ) * badAll C lab +
        2 / (((Fintype.card α - H).descFactorial 2 : ℕ) : ℝ) * midAll C lab) +
      2 * ∑ t ∈ Icc lo H, (8 * (((t - lo : ℕ) : ℝ) / (lo : ℝ)) +
          ε * (((t - lo : ℕ) : ℝ) ^ 2 / (Fintype.card α : ℝ))) *
          #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t ∈ C)) +
      1 / (ε * (1 - r)) *
        (390 * (Fintype.card α : ℝ) / ((Fintype.card α - H : ℕ) : ℝ) * noLive C H * (2 / (w : ℝ)) +
         ((Nat.log 2 ((H - lo) / (8 * w)) + 1 : ℕ) : ℝ) *
           (780 * (Fintype.card α : ℝ) / ((Fintype.card α - H : ℕ) : ℝ) ^ 2 * liveAll C) +
         4368 * (Fintype.card α : ℝ) / (((Fintype.card α - H : ℕ) : ℝ) *
            (((Fintype.card α - H).descFactorial 2 : ℕ) : ℝ)) * midAll C lab * (((H - lo : ℕ) : ℝ) / 4) +
         ((Nat.log 2 ((H - lo) / (8 * w)) + 1 : ℕ) : ℝ) *
           (6696 * (Fintype.card α : ℝ) / ((Fintype.card α - H : ℕ) : ℝ) ^ 2 * ((Fintype.card α)! : ℝ))) +
      1456 / ε * (4 * (Fintype.card α : ℝ) / (((Fintype.card α - H).descFactorial 2 : ℕ) : ℝ) /
        (1 - r) * badAll C lab) := by
  have hHm2 : H + 2 ≤ Fintype.card α := by omega
  have hm : 0 < Fintype.card α := by omega
  have h1r : 0 < 1 - r := by linarith
  have hN0 := noLive_nonneg C H
  have hMA0 := midAll_nonneg C lab
  have hMH : (0:ℝ) < ((Fintype.card α - H : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < Fintype.card α - H by omega)
  have hDpos : (0:ℝ) < (((Fintype.card α - H).descFactorial 2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (by omega)
  have hfin := propV_finite C lab hHm.le hC hlab hP1 hExc hr hret (ell lo (8 * w))
    (ell_ok hw hz₀ hroom hHm) (Dy lo H w) (Bk lo w) (Sk w) (Rk w) (T₁ lo w) (T₂ lo H w) (A₀ lo w)
    (Jk w) (Mu (Fintype.card α) w) hε (Γ := 1456 / ε) (by positivity)
    (fun k hk => dyad_ok hw hz₀ hG hsmall hHm hk) (cover hw) (disjoint hw) (zf lo (8 * w))
    (fun t _ => zf_ok hw t) (fun k _ t ht => weight_ok hw hm hε ht)
  have hshort := shortSum_le C lab (ell lo (8 * w)) hC hHm2
  have hedge := edgeSum_le C lab (fun u hu => (hC u hu).2) hHm2 hr
  have hedge' := mul_le_mul_of_nonneg_left hedge (by positivity : (0:ℝ) ≤ 1456 / ε)
  -- the dyads
  set M := ((Fintype.card α - H : ℕ) : ℝ) with hM
  set D := (((Fintype.card α - H).descFactorial 2 : ℕ) : ℝ) with hDdef
  set f : ℕ → ℝ := fun t => (8 * (((t - lo : ℕ) : ℝ) / (lo : ℝ)) +
      ε * (((t - lo : ℕ) : ℝ) ^ 2 / (Fintype.card α : ℝ))) *
      #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t ∈ C)) with hf
  have hf0 : ∀ t, 0 ≤ f t := fun t => by rw [hf]; positivity
  set A := 390 * (Fintype.card α : ℝ) / M * noLive C H with hA
  set B := 780 * (Fintype.card α : ℝ) / M ^ 2 * liveAll C with hB
  set Cc := 4368 * (Fintype.card α : ℝ) / (M * D) * midAll C lab with hCc
  set Dd := 6696 * (Fintype.card α : ℝ) / M ^ 2 * ((Fintype.card α)! : ℝ) with hDd
  have hA0 : 0 ≤ A := by
    rw [hA]; exact mul_nonneg (div_nonneg (by positivity) hMH.le) hN0
  have hCc0 : 0 ≤ Cc := by
    rw [hCc]; exact mul_nonneg (div_nonneg (by positivity) (mul_pos hMH hDpos).le) hMA0
  have hdy : ∑ k ∈ Dy lo H w, dyadMain C lab H (Bk lo w k) (Sk w k) (Rk w k) (T₁ lo w k) (T₂ lo H w k)
      (Jk w k) r (Mu (Fintype.card α) w k) ε ≤
      ∑ k ∈ Dy lo H w, (2 * ∑ t ∈ Icc (T₁ lo w k) (T₂ lo H w k), f t +
        1 / (ε * (1 - r)) * (A * (1 / (Sk w k : ℝ)) + B + Cc * (Sk w k : ℝ) + Dd)) := by
    apply sum_le_sum; intro k hk
    obtain ⟨hb1, _, ht2, _⟩ := dyad_ok (G := G) (Ex := Ex) (m := Fintype.card α) hw hz₀ hG hsmall hHm hk
    have := dyadMain_le C lab (k := k) hw hlo hC hHm2 (by omega) hr hε
    rw [hf]
    exact this
  have hsum : ∑ k ∈ Dy lo H w, (2 * ∑ t ∈ Icc (T₁ lo w k) (T₂ lo H w k), f t +
        1 / (ε * (1 - r)) * (A * (1 / (Sk w k : ℝ)) + B + Cc * (Sk w k : ℝ) + Dd)) =
      2 * ∑ k ∈ Dy lo H w, ∑ t ∈ Icc (T₁ lo w k) (T₂ lo H w k), f t +
        1 / (ε * (1 - r)) * (A * ∑ k ∈ Dy lo H w, (1 / (Sk w k : ℝ)) + ((#(Dy lo H w) : ℕ) : ℝ) * B +
          Cc * ∑ k ∈ Dy lo H w, (Sk w k : ℝ) + ((#(Dy lo H w) : ℕ) : ℝ) * Dd) := by
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, sum_add_distrib, sum_add_distrib,
      ← mul_sum, ← mul_sum, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, ← mul_sum, hB]
    ring
  have hcard : ((#(Dy lo H w) : ℕ) : ℝ) = ((Nat.log 2 ((H - lo) / (8 * w)) + 1 : ℕ) : ℝ) := by
    unfold Dy; rw [card_range]
  have p1 := sum_dyads_le (lo := lo) (H := H) hw f hf0
  have p2 := mul_le_mul_of_nonneg_left (sum_inv_Sk (lo := lo) (H := H) hw) hA0
  have p3 := mul_le_mul_of_nonneg_left (sum_Sk hw hz₀) hCc0
  have hc0 : 0 ≤ 1 / (ε * (1 - r)) := by positivity
  have hinner : A * ∑ k ∈ Dy lo H w, (1 / (Sk w k : ℝ)) + ((#(Dy lo H w) : ℕ) : ℝ) * B +
        Cc * ∑ k ∈ Dy lo H w, (Sk w k : ℝ) + ((#(Dy lo H w) : ℕ) : ℝ) * Dd ≤
      A * (2 / (w : ℝ)) + ((Nat.log 2 ((H - lo) / (8 * w)) + 1 : ℕ) : ℝ) * B +
        Cc * (((H - lo : ℕ) : ℝ) / 4) + ((Nat.log 2 ((H - lo) / (8 * w)) + 1 : ℕ) : ℝ) * Dd := by
    rw [hcard]; linarith
  have hfinal := mul_le_mul_of_nonneg_left hinner hc0
  rw [hsum] at hdy
  linarith

end PropVDyadic


