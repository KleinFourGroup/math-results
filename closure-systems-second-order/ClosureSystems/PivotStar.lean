import ClosureSystems.PivotInstance
import ClosureSystems.StarVariance

/-!
# The star variance bound on the chain model (C7 instantiation)

Step C7 of Proposition V (notes/one_log_blueprint.md). Keep the setting of Research/PivotInstance.lean:
a site `w` of size `t`, a height `b`, `d = t - b`, and `f_x(D) = E[ψ_x | X_b = w ∖ D, X_t = w]`. Suppose
now that each `ψ_x` depends only on the sites of size `≤ c = b - s`. Then:

* `fx_eq_avg`: `f_x(D) = C(b,c)⁻¹ Σ_{y ⊆ w ∖ D, |y| = c} φ_x(y)`, with `φ_x(y) = E[ψ_x | X_c = y]`
  (from `PoolChain.avg_past`);
* `fx_eq_avgOn`: hence `f_x(A ∪ {x}) = avgUp h_x (A)` on the ground `w ∖ {x}`, with `M = d - 1 + s`
  and `h_x(B) = φ_x((w ∖ {x}) ∖ B)`;
* `star_on`: `StarVariance.star_total` moved onto a finite set;
* `star_pivot`: for each `x ∈ w`, with `e_x = E_D f_x` and `q_x = E_D f_x(1 - f_x)` (`D` uniform among
  the `d`-subsets of `w`),

      e_x (1 - e_x/p) ≤ ((d - 1 + s)/s) q_x,   p = d/t;

* `pivot_star` (C5 + C6 + C7): `P(E | X_t = w) ≤ 8p + εm + (16/(εm)) (((d-1+s)/s) Σ_x q_x + E_D g)`.

In the proof `ψ_x = Y_x` takes values in `{0,1}`, so `q_x = E_D Var(Y_x | D)`, and `(d - 1 + s)/s ≤ 13` on
a dyad.
-/

open Finset
open scoped Nat

namespace PivotStar

open ChainModel PivotInstance

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ## The star variance bound on a finite set -/

/-- Average of `h` over the `M`-subsets of `G` containing `A`. -/
noncomputable def avgOn (G : Finset α) (M : ℕ) (h : Finset α → ℝ) (A : Finset α) : ℝ :=
  (∑ B ∈ (G.powersetCard M).filter (fun B => A ⊆ B), h B) / (((#G - #A).choose (M - #A) : ℕ) : ℝ)

/-- Mean over the `j`-subsets of `G`. -/
noncomputable def EOn (G : Finset α) (j : ℕ) (g : Finset α → ℝ) : ℝ :=
  (∑ A ∈ G.powersetCard j, g A) / (((#G).choose j : ℕ) : ℝ)

lemma emb_mem (G : Finset α) {j : ℕ} {B : Finset G} (hB : B ∈ StarVariance.lev G j) :
    emb G B ∈ G.powersetCard j := by
  rw [mem_powersetCard]
  refine ⟨emb_subset G B, ?_⟩
  unfold emb; rw [card_map]; exact (mem_powersetCard.mp hB).2

lemma avgUp_emb (G : Finset α) (M : ℕ) (h : Finset α → ℝ) (A : Finset G) :
    StarVariance.avgUp M (fun B => h (emb G B)) A = avgOn G M h (emb G A) := by
  unfold StarVariance.avgUp avgOn
  have hcardA : #(emb G A) = #A := by unfold emb; rw [card_map]
  rw [Fintype.card_coe, hcardA]
  congr 1
  rw [sum_filter, sum_filter, ← sum_lev_eq G M (fun B => if emb G A ⊆ B then h B else 0)]
  apply sum_congr rfl
  intro B _
  have hsub : (A ⊆ B) ↔ (emb G A ⊆ emb G B) := by unfold emb; exact map_subset_map.symm
  by_cases hAB : A ⊆ B
  · rw [if_pos hAB, if_pos (hsub.mp hAB)]
  · rw [if_neg hAB, if_neg (fun h' => hAB (hsub.mpr h'))]

lemma E_emb (G : Finset α) (j : ℕ) (g : Finset α → ℝ) :
    StarVariance.E j (fun A => g (emb G A)) = EOn G j g := by
  unfold StarVariance.E StarVariance.S EOn
  rw [Fintype.card_coe]
  congr 1
  simp only [mul_one]
  exact sum_lev_eq G j g

/-- **Star variance on a finite set.** -/
theorem star_on (G : Finset α) {M ℓ : ℕ} (hMN : M ≤ #G) (hℓM : ℓ < M) (h : Finset α → ℝ)
    (h0 : ∀ B ∈ G.powersetCard M, 0 ≤ h B) (h1 : ∀ B ∈ G.powersetCard M, h B ≤ 1) :
    EOn G ℓ (avgOn G M h) * (1 - EOn G ℓ (avgOn G M h)) ≤
      (M / (M - ℓ : ℝ)) * EOn G ℓ (fun A => avgOn G M h A * (1 - avgOn G M h A)) := by
  have hst := StarVariance.star_total (β := G) (M := M) (ℓ := ℓ)
    (by rw [Fintype.card_coe]; exact hMN) hℓM (fun B => h (emb G B))
    (fun B hB => h0 _ (emb_mem G hB)) (fun B hB => h1 _ (emb_mem G hB))
  have e1 : StarVariance.E ℓ (StarVariance.avgUp M (fun B => h (emb G B))) =
      EOn G ℓ (avgOn G M h) := by
    rw [← E_emb]; congr 1; funext A; exact avgUp_emb G M h A
  have e2 : StarVariance.E ℓ (fun A => StarVariance.avgUp M (fun B => h (emb G B)) A *
      (1 - StarVariance.avgUp M (fun B => h (emb G B)) A)) =
      EOn G ℓ (fun A => avgOn G M h A * (1 - avgOn G M h A)) := by
    rw [← E_emb]; congr 1; funext A; rw [avgUp_emb]
  rw [e1, e2] at hst
  exact hst

/-! ## `f_x` as an up-average -/

/-- `φ_x(y) = E[ψ_x | X_c = y]`. -/
noncomputable def phi (ψ : α → (ℕ → Finset α) → ℝ) (c : ℕ) (x : α) (y : Finset α) : ℝ :=
  (∑ τ ∈ univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ c = y), ψ x (pre τ)) /
    (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ c = y)) : ℝ)

lemma phi_nonneg (ψ : α → (ℕ → Finset α) → ℝ) (c : ℕ) (x : α) (y : Finset α)
    (hψ0 : ∀ f, 0 ≤ ψ x f) : 0 ≤ phi ψ c x y :=
  div_nonneg (sum_nonneg (fun τ _ => hψ0 _)) (Nat.cast_nonneg _)

lemma phi_le_one (ψ : α → (ℕ → Finset α) → ℝ) (c : ℕ) (x : α) (y : Finset α)
    (hψ1 : ∀ f, ψ x f ≤ 1) : phi ψ c x y ≤ 1 := by
  unfold phi
  apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
  calc ∑ τ ∈ univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ c = y), ψ x (pre τ)
      ≤ ∑ τ ∈ univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ c = y), (1 : ℝ) :=
        sum_le_sum (fun τ _ => hψ1 _)
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_one]

/-- **`f_x` averages the past (C7).** -/
lemma fx_eq_avg (ψ : α → (ℕ → Finset α) → ℝ) {b c t : ℕ} {w D : Finset α} {x : α} (hw : #w = t)
    (hbt : b ≤ t) (hcb : c ≤ b) (hD : D ∈ powersetCard (t - b) w) (hx : x ∈ D)
    (hψ : ∀ f g : ℕ → Finset α, (∀ i, i ≤ c → f i = g i) → ψ x f = ψ x g) :
    fx ψ b t w x D = (∑ y ∈ powersetCard c (w \ D), phi ψ c x y) / ((b.choose c : ℕ) : ℝ) := by
  have hD' := mem_powersetCard.mp hD
  have hv : #(w \ D) = b := by rw [card_sdiff_of_subset hD'.1, hw, hD'.2]; omega
  have hap := PoolChain.avg_past (c := c) (b := b) (t := t) (v := w \ D) (w := w) sdiff_subset hv hw
    hcb (ψ x) hψ
  have hN : (0 : ℝ) < #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
      pre τ b = w \ D ∧ pre τ t = w)) := by
    rw [bridge_card hw hbt hD]; push_cast; positivity
  have hC : (0 : ℝ) < ((b.choose c : ℕ) : ℝ) := by exact_mod_cast Nat.choose_pos hcb
  unfold fx
  rw [if_pos hx]
  unfold phi
  rw [div_eq_div_iff hN.ne' hC.ne']
  push_cast at hap ⊢
  rw [hap]
  ring

/-- Supersets of `A` in `w ∖ {x}` correspond to subsets of `w ∖ (A ∪ {x})` by complement. -/
lemma avg_reindex {w A : Finset α} {x : α} (hx : x ∈ w) (hA : A ⊆ w.erase x) {c M : ℕ}
    (hM : M + c = #w - 1) (F : Finset α → ℝ) :
    ∑ B ∈ ((w.erase x).powersetCard M).filter (fun B => A ⊆ B), F ((w.erase x) \ B) =
      ∑ y ∈ powersetCard c (w \ insert x A), F y := by
  have hcard : #(w.erase x) = #w - 1 := card_erase_of_mem hx
  apply sum_nbij' (fun B => (w.erase x) \ B) (fun y => (w.erase x) \ y)
  · intro B hB
    simp only [mem_filter, mem_powersetCard] at hB ⊢
    obtain ⟨⟨hBw, hBM⟩, hAB⟩ := hB
    constructor
    · intro z hz
      rw [mem_sdiff, mem_erase] at hz
      rw [mem_sdiff, mem_insert]
      refine ⟨hz.1.2, ?_⟩
      rintro (h | h)
      · exact hz.1.1 h
      · exact hz.2 (hAB h)
    · rw [card_sdiff_of_subset hBw, hBM]
      have : M ≤ #(w.erase x) := hBM ▸ card_le_card hBw
      omega
  · intro y hy
    simp only [mem_filter, mem_powersetCard] at hy ⊢
    obtain ⟨hyw, hyc⟩ := hy
    have hyw' : y ⊆ w.erase x := by
      intro z hz
      have := hyw hz
      rw [mem_sdiff, mem_insert, not_or] at this
      exact mem_erase.mpr ⟨this.2.1, this.1⟩
    refine ⟨⟨sdiff_subset, ?_⟩, ?_⟩
    · rw [card_sdiff_of_subset hyw', hyc]
      have : c ≤ #(w.erase x) := hyc ▸ card_le_card hyw'
      omega
    · intro a ha
      rw [mem_sdiff]
      refine ⟨hA ha, fun hay => ?_⟩
      have := hyw hay
      rw [mem_sdiff, mem_insert] at this
      exact this.2 (Or.inr ha)
  · intro B hB
    simp only [mem_filter, mem_powersetCard] at hB
    exact Finset.sdiff_sdiff_eq_self hB.1.1
  · intro y hy
    simp only [mem_powersetCard] at hy
    have hyw' : y ⊆ w.erase x := by
      intro z hz
      have := hy.1 hz
      rw [mem_sdiff, mem_insert, not_or] at this
      exact mem_erase.mpr ⟨this.2.1, this.1⟩
    exact Finset.sdiff_sdiff_eq_self hyw'
  · intro B _; rfl

/-- **`f_x` is an up-average on `w ∖ {x}` (C7).** -/
lemma fx_eq_avgOn (ψ : α → (ℕ → Finset α) → ℝ) {b c t : ℕ} {w A : Finset α} {x : α} (hw : #w = t)
    (hx : x ∈ w) (hbt : b < t) (hcb : c ≤ b) (hA : A ∈ powersetCard (t - b - 1) (w.erase x))
    (hψ : ∀ f g : ℕ → Finset α, (∀ i, i ≤ c → f i = g i) → ψ x f = ψ x g) :
    fx ψ b t w x (insert x A) =
      avgOn (w.erase x) (t - 1 - c) (fun B => phi ψ c x ((w.erase x) \ B)) A := by
  have hA' := mem_powersetCard.mp hA
  have hxA : x ∉ A := fun h => (mem_erase.mp (hA'.1 h)).1 rfl
  have hD : insert x A ∈ powersetCard (t - b) w := by
    rw [mem_powersetCard]
    refine ⟨insert_subset hx (hA'.1.trans (erase_subset x w)), ?_⟩
    rw [card_insert_of_notMem hxA, hA'.2]; omega
  rw [fx_eq_avg ψ hw hbt.le hcb hD (mem_insert_self x A) hψ]
  unfold avgOn
  have hwe : #(w.erase x) = t - 1 := by rw [card_erase_of_mem hx, hw]
  rw [avg_reindex hx hA'.1 (c := c) (M := t - 1 - c) (by rw [hw]; omega), hwe, hA'.2,
    show t - 1 - (t - b - 1) = b by omega, show t - 1 - c - (t - b - 1) = b - c by omega,
    Nat.choose_symm hcb]

/-! ## Sums over `D` through `x` -/

lemma sum_through (w : Finset α) {x : α} (hx : x ∈ w) {d : ℕ} (hd : 1 ≤ d) (F : Finset α → ℝ)
    (hF : ∀ D, x ∉ D → F D = 0) :
    ∑ D ∈ powersetCard d w, F D = ∑ A ∈ powersetCard (d - 1) (w.erase x), F (insert x A) := by
  rw [← sum_filter_of_ne (p := fun D => x ∈ D) (fun D _ hD => by by_contra h; exact hD (hF D h))]
  apply sum_nbij' (fun D => D.erase x) (fun A => insert x A)
  · intro D hD
    simp only [mem_filter, mem_powersetCard] at hD ⊢
    refine ⟨erase_subset_erase x hD.1.1, ?_⟩
    rw [card_erase_of_mem hD.2, hD.1.2]
  · intro A hA
    simp only [mem_filter, mem_powersetCard] at hA ⊢
    have hxA : x ∉ A := fun h => (mem_erase.mp (hA.1 h)).1 rfl
    refine ⟨⟨insert_subset hx (hA.1.trans (erase_subset x w)), ?_⟩, mem_insert_self x A⟩
    rw [card_insert_of_notMem hxA, hA.2]; omega
  · intro D hD
    simp only [mem_filter, mem_powersetCard] at hD
    exact insert_erase hD.2
  · intro A hA
    simp only [mem_powersetCard] at hA
    exact erase_insert (fun h => (mem_erase.mp (hA.1 h)).1 rfl)
  · intro D hD
    simp only [mem_filter, mem_powersetCard] at hD
    rw [insert_erase hD.2]

/-! ## C7 for one label, and the assembled pivot bound -/

/-- **The star variance bound at the pivot (C7).** -/
theorem star_pivot (ψ : α → (ℕ → Finset α) → ℝ) {b c t : ℕ} {w : Finset α} {x : α} (hw : #w = t)
    (hx : x ∈ w) (hbt : b < t) (hcb : c < b)
    (hψ0 : ∀ f, 0 ≤ ψ x f) (hψ1 : ∀ f, ψ x f ≤ 1)
    (hψ : ∀ f g : ℕ → Finset α, (∀ i, i ≤ c → f i = g i) → ψ x f = ψ x g) :
    (∑ D ∈ powersetCard (t - b) w, fx ψ b t w x D) / ((t.choose (t - b) : ℕ) : ℝ) *
        (1 - (∑ D ∈ powersetCard (t - b) w, fx ψ b t w x D) / ((t.choose (t - b) : ℕ) : ℝ) /
          ((t - b : ℕ) / (t : ℝ))) ≤
      ((t - b - 1 + (b - c) : ℕ) / ((b - c : ℕ) : ℝ)) *
        ((∑ D ∈ powersetCard (t - b) w, fx ψ b t w x D * (1 - fx ψ b t w x D)) /
          ((t.choose (t - b) : ℕ) : ℝ)) := by
  set d := t - b with hd
  set M := t - 1 - c with hM
  set ℓ := d - 1 with hℓ
  set G := w.erase x with hG
  set h : Finset α → ℝ := fun B => phi ψ c x (G \ B) with hh
  have hGc : #G = t - 1 := by rw [hG, card_erase_of_mem hx, hw]
  have hd1 : 1 ≤ d := by omega
  have ht0 : 0 < t := by omega
  -- the two sums through x
  have hfoff : ∀ D, x ∉ D → fx ψ b t w x D = 0 := by intro D hD; unfold fx; rw [if_neg hD]
  have hs1 : ∑ D ∈ powersetCard d w, fx ψ b t w x D = ∑ A ∈ G.powersetCard ℓ, avgOn G M h A := by
    rw [sum_through w hx hd1 _ hfoff]
    apply sum_congr rfl; intro A hA
    exact fx_eq_avgOn ψ hw hx hbt hcb.le hA hψ
  have hs2 : ∑ D ∈ powersetCard d w, fx ψ b t w x D * (1 - fx ψ b t w x D) =
      ∑ A ∈ G.powersetCard ℓ, avgOn G M h A * (1 - avgOn G M h A) := by
    rw [sum_through w hx hd1 _ (fun D hD => by rw [hfoff D hD, zero_mul])]
    apply sum_congr rfl; intro A hA
    rw [fx_eq_avgOn ψ hw hx hbt hcb.le hA hψ]
  -- the star bound on G
  have hstar := star_on G (M := M) (ℓ := ℓ) (by rw [hGc]; omega) (by omega) h
    (fun B _ => phi_nonneg ψ c x _ hψ0) (fun B _ => phi_le_one ψ c x _ hψ1)
  -- p · (mean over A) = mean over D
  have hchoose : ((t.choose d : ℕ) : ℝ) * (d : ℝ) = ((G.card.choose ℓ : ℕ) : ℝ) * (t : ℝ) := by
    rw [hGc]
    have := Nat.add_one_mul_choose_eq (t - 1) (d - 1)
    rw [show t - 1 + 1 = t by omega, show d - 1 + 1 = d by omega] at this
    have h' : (t : ℝ) * ((t - 1).choose (d - 1) : ℝ) = ((t.choose d : ℕ) : ℝ) * (d : ℝ) := by
      exact_mod_cast this
    rw [hℓ]; linarith
  have hCt : (0 : ℝ) < ((t.choose d : ℕ) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hCG : (0 : ℝ) < ((G.card.choose ℓ : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by rw [hGc]; omega)
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have htR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht0
  set a := EOn G ℓ (avgOn G M h) with ha
  set q := EOn G ℓ (fun A => avgOn G M h A * (1 - avgOn G M h A)) with hq
  have hconv : ∀ S : ℝ, S / ((t.choose d : ℕ) : ℝ) = (d / t) * (S / ((G.card.choose ℓ : ℕ) : ℝ)) := by
    intro S
    calc S / ((t.choose d : ℕ) : ℝ) = S * d / (((t.choose d : ℕ) : ℝ) * d) :=
          (mul_div_mul_right _ _ hdR.ne').symm
      _ = S * d / (((G.card.choose ℓ : ℕ) : ℝ) * t) := by rw [hchoose]
      _ = (d / t) * (S / ((G.card.choose ℓ : ℕ) : ℝ)) := by
          field_simp
  have hE1 : (∑ D ∈ powersetCard d w, fx ψ b t w x D) / ((t.choose d : ℕ) : ℝ) = (d / t) * a := by
    rw [hs1, ha, hconv]; rfl
  have hE2 : (∑ D ∈ powersetCard d w, fx ψ b t w x D * (1 - fx ψ b t w x D)) /
      ((t.choose d : ℕ) : ℝ) = (d / t) * q := by
    rw [hs2, hq, hconv]; rfl
  rw [hE1, hE2]
  have hMℓ : ((M : ℕ) : ℝ) / ((M : ℝ) - (ℓ : ℝ)) = ((d - 1 + (b - c) : ℕ) : ℝ) / ((b - c : ℕ) : ℝ) := by
    have e1 : M = d - 1 + (b - c) := by omega
    have e2 : ((M : ℕ) : ℝ) - ((ℓ : ℕ) : ℝ) = ((b - c : ℕ) : ℝ) := by
      have : M = ℓ + (b - c) := by omega
      rw [this]; push_cast; ring
    rw [e2, e1]
  rw [hMℓ] at hstar
  have hpa : (d / t : ℝ) * a * (1 - (d / t : ℝ) * a / ((d : ℝ) / t)) = (d / t : ℝ) * (a * (1 - a)) := by
    field_simp
  rw [hpa]
  calc (d / t : ℝ) * (a * (1 - a))
      ≤ (d / t : ℝ) * (((d - 1 + (b - c) : ℕ) : ℝ) / ((b - c : ℕ) : ℝ) * q) :=
        mul_le_mul_of_nonneg_left hstar (by positivity)
    _ = _ := by ring

/-- **The pivot bound through C7 (C5 + C6 + C7).** -/
theorem pivot_star (ψ : α → (ℕ → Finset α) → ℝ) (E : (ℕ → Finset α) → Prop) [DecidablePred E]
    (g : Finset α → ℝ) {b c t : ℕ} {w : Finset α} (hw : #w = t) (hbt : b ≤ t) (hd : 3 ≤ t - b)
    (hcb : c < b)
    (hψ0 : ∀ x f, 0 ≤ ψ x f) (hψ1 : ∀ x f, ψ x f ≤ 1) (hg : ∀ v, 0 ≤ g v)
    (hψ : ∀ x, ∀ f g : ℕ → Finset α, (∀ i, i ≤ c → f i = g i) → ψ x f = ψ x g)
    (hE : ∀ τ : α ≃ Fin (Fintype.card α), pre τ t = w → E (pre τ) →
      1 ≤ ∑ x ∈ w \ pre τ b, ψ x (pre τ))
    (hsum : ∀ τ : α ≃ Fin (Fintype.card α), pre τ t = w →
      ∑ x ∈ w \ pre τ b, ψ x (pre τ) ≤ 1 + g (pre τ b))
    {m ε : ℝ} (hm : 0 < m) (hε : 0 < ε) :
    (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t = w ∧ E (pre τ))) : ℝ) /
        #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t = w)) ≤
      8 * ((t - b : ℕ) / (t : ℝ)) + ε * m + 16 / (ε * m) *
        (((t - b - 1 + (b - c) : ℕ) / ((b - c : ℕ) : ℝ)) *
            ∑ x ∈ w, (∑ D ∈ powersetCard (t - b) w, fx ψ b t w x D * (1 - fx ψ b t w x D)) /
              ((t.choose (t - b) : ℕ) : ℝ) +
          HyperPairs.ex (t - b) (fun D : Finset w => g (w \ emb w D))) := by
  refine (pivot_chain ψ E g hw hbt hd hψ0 hψ1 hg hE hsum hm hε).trans ?_
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add _ le_rfl
  rw [mul_sum]
  rw [← sum_coe_sort w (fun x => ((t - b - 1 + (b - c) : ℕ) / ((b - c : ℕ) : ℝ)) *
    ((∑ D ∈ powersetCard (t - b) w, fx ψ b t w x D * (1 - fx ψ b t w x D)) /
      ((t.choose (t - b) : ℕ) : ℝ)))]
  apply sum_le_sum
  intro x _
  rw [ex_fw ψ hw x]
  exact star_pivot ψ hw x.2 (by omega) hcb (hψ0 x) (hψ1 x) (hψ x)

end PivotStar

