import ClosureSystems.ChainModel
import ClosureSystems.AntichainCut

/-!
# The random-cut lemma on the chain model (notes/one_log_blueprint.md, C8)

Fix a site `v` of size `b` and a family `F` of subsets of `v` that is an antichain. On the past of `v`
(the sites `X_{b-k}`, `k` = deletion size), let `Y_J` be the event of a site of `F` at deletion size
`≥ J`.

* `hit_prob`: `P(Y_J | X_b = v) = Σ_{k=J}^{b} #{u ∈ F : |u| = b - k} / C(b, k)`. A chain meets an
  antichain at most once, and `P(X_{b-k} = u | X_b = v) = 1/C(b, k)`.
* `complement_family`: the complements `v ∖ u`, as subsets of the subtype `↥v`, form an antichain `G`
  with `#(G.slice k) = #{u ∈ F : |u| = b - k}`; so `P(Y_J | X_b = v) = 1 - miss G - hit G (J-1)` in the
  notation of `AntichainCut`.
* `cut_on_chain`: for cut levels `Js ⊆ [1, R]` with `R ≤ b`,
      Σ_{J ∈ Js} P(Y_J | v) (1 - P(Y_J | v)) ≤ (R + #Js) · η(v),
  where `η(v)` is the chance that the past of `v` misses `F`. This is the bound
  `E_J Var(Y_x | v, J) ≤ ((R + #J)/#J) η(v)` of C8, now for the actual past of the chain.
-/

open Finset
open scoped Nat

namespace CutOnChain

open ChainModel

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma pre_mono' (τ : α ≃ Fin (Fintype.card α)) {i j : ℕ} (hij : i ≤ j) : pre τ i ⊆ pre τ j := by
  intro x hx; rw [mem_pre] at hx ⊢; omega

/-- The members of `F` inside `v` of size `i`. -/
def lvlF (F : Finset (Finset α)) (v : Finset α) (i : ℕ) : Finset (Finset α) :=
  F.filter (fun u => u ⊆ v ∧ #u = i)

/-- **Hits of an antichain on the past.** -/
theorem hit_count {b J : ℕ} {v : Finset α} (hv : #v = b) (F : Finset (Finset α))
    (hF : IsAntichain (· ⊆ ·) (F : Set (Finset α))) :
    #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
      pre τ b = v ∧ ∃ k ∈ Icc J b, pre τ (b - k) ∈ F)) =
      ∑ k ∈ Icc J b, #(lvlF F v (b - k)) * ((b - k)! * k ! * (Fintype.card α - b)!) := by
  have hbm : b ≤ Fintype.card α := hv ▸ card_le_univ v
  have hU : univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
      pre τ b = v ∧ ∃ k ∈ Icc J b, pre τ (b - k) ∈ F) =
      (Icc J b).biUnion (fun k => univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
        pre τ b = v ∧ pre τ (b - k) ∈ F)) := by
    ext τ; simp only [mem_filter, mem_univ, true_and, mem_biUnion]
    constructor
    · rintro ⟨h1, k, hk, h2⟩; exact ⟨k, hk, h1, h2⟩
    · rintro ⟨k, hk, h1, h2⟩; exact ⟨h1, k, hk, h2⟩
  rw [hU, card_biUnion]
  · apply sum_congr rfl; intro k hk
    have hkb : k ≤ b := (mem_Icc.mp hk).2
    rw [card_eq_sum_card_fiberwise (f := fun τ => pre τ (b - k)) (t := lvlF F v (b - k))]
    · have hterm : ∀ u ∈ lvlF F v (b - k),
          #((univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
            pre τ b = v ∧ pre τ (b - k) ∈ F)).filter (fun τ => pre τ (b - k) = u)) =
            (b - k)! * k ! * (Fintype.card α - b)! := by
        intro u hu
        simp only [lvlF, mem_filter] at hu
        have hpc := pair_count hu.2.1 hu.2.2 hv
        rw [show b - (b - k) = k by omega] at hpc
        rw [filter_filter, ← hpc]
        congr 1; apply filter_congr; intro τ _
        constructor
        · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h3, h1⟩
        · rintro ⟨h3, h1⟩; exact ⟨⟨h1, h3 ▸ hu.1⟩, h3⟩
      rw [sum_congr rfl hterm, sum_const, smul_eq_mul]
    · intro τ hτ
      try simp only [mem_coe] at hτ ⊢
      simp only [mem_filter, mem_univ, true_and] at hτ
      simp only [lvlF, mem_filter]
      exact ⟨hτ.2, hτ.1 ▸ pre_mono' τ (Nat.sub_le b k), card_pre τ (by omega)⟩
  · -- different deletion sizes are disjoint: a chain meets an antichain at most once
    intro k hk k' hk' hne
    simp only [coe_Icc, Set.mem_Icc] at hk hk'
    rw [Function.onFun, disjoint_left]
    intro τ h1 h2
    simp only [mem_filter, mem_univ, true_and] at h1 h2
    have c1 := card_pre τ (show b - k ≤ Fintype.card α by omega)
    have c2 := card_pre τ (show b - k' ≤ Fintype.card α by omega)
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · -- b - k' < b - k
      have hsub : pre τ (b - k') ⊆ pre τ (b - k) := pre_mono' τ (by omega)
      have hne' : pre τ (b - k') ≠ pre τ (b - k) := by
        intro h; rw [h] at c2; omega
      exact hF h2.2 h1.2 hne' hsub
    · have hsub : pre τ (b - k) ⊆ pre τ (b - k') := pre_mono' τ (by omega)
      have hne' : pre τ (b - k) ≠ pre τ (b - k') := by
        intro h; rw [h] at c1; omega
      exact hF h1.2 h2.2 hne' hsub

/-- **The hit probability.** `P(Y_J | X_b = v) = Σ_{k=J}^{b} #{u ∈ F, u ⊆ v, |u| = b-k} / C(b, k)`. -/
theorem hit_prob {b J : ℕ} {v : Finset α} (hv : #v = b) (F : Finset (Finset α))
    (hF : IsAntichain (· ⊆ ·) (F : Set (Finset α))) :
    (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
      pre τ b = v ∧ ∃ k ∈ Icc J b, pre τ (b - k) ∈ F)) : ℝ) /
      #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v)) =
      ∑ k ∈ Icc J b, (#(lvlF F v (b - k)) : ℝ) / (b.choose k : ℝ) := by
  have hbm : b ≤ Fintype.card α := hv ▸ card_le_univ v
  rw [hit_count hv F hF, level_count hv]
  push_cast
  rw [sum_div]
  apply sum_congr rfl; intro k hk
  have hkb : k ≤ b := (mem_Icc.mp hk).2
  have hc := Nat.choose_mul_factorial_mul_factorial hkb
  have hc' : ((b.choose k : ℕ) : ℝ) * (k ! : ℝ) * ((b - k)! : ℝ) = (b ! : ℝ) := by exact_mod_cast hc
  have h1 : (0:ℝ) < (b.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkb
  have h2 : (0:ℝ) < ((Fintype.card α - b)! : ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [← hc']
  field_simp

/-! ## The complement antichain on `↥v` -/

/-- The complements in `v` of the members of `F`, as subsets of the subtype `↥v`. -/
def compl (F : Finset (Finset α)) (v : Finset α) : Finset (Finset {x // x ∈ v}) :=
  univ.filter (fun T => v \ T.map (Function.Embedding.subtype _) ∈ F)

lemma map_sub (v : Finset α) (T : Finset {x // x ∈ v}) : T.map (Function.Embedding.subtype _) ⊆ v := by
  intro x hx
  rw [mem_map] at hx
  obtain ⟨y, _, rfl⟩ := hx
  exact y.2

lemma compl_antichain (F : Finset (Finset α)) (v : Finset α)
    (hF : IsAntichain (· ⊆ ·) (F : Set (Finset α))) :
    IsAntichain (· ⊆ ·) ((compl F v : Finset (Finset {x // x ∈ v})) : Set (Finset {x // x ∈ v})) := by
  intro T₁ h₁ T₂ h₂ hne hsub
  simp only [compl, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at h₁ h₂
  apply hF h₂ h₁ _ (sdiff_subset_sdiff (Subset.refl v) (map_subset_map.mpr hsub))
  intro heq
  apply hne
  have e : T₂.map (Function.Embedding.subtype _) = T₁.map (Function.Embedding.subtype _) := by
    have k1 := Finset.sdiff_sdiff_eq_self (map_sub v T₁)
    have k2 := Finset.sdiff_sdiff_eq_self (map_sub v T₂)
    rw [← k1, ← k2, heq]
  exact (map_injective _ e).symm

lemma card_compl_slice (F : Finset (Finset α)) {v : Finset α} {b k : ℕ} (hv : #v = b) (hkb : k ≤ b) :
    #((compl F v).slice k) = #(lvlF F v (b - k)) := by
  apply card_nbij' (fun T => v \ T.map (Function.Embedding.subtype _))
    (fun u => (v \ u).subtype (· ∈ v))
  · intro T hT
    simp only [coe_filter, mem_slice, compl, mem_filter, mem_univ, true_and, mem_coe,
      Set.mem_setOf_eq] at hT
    simp only [lvlF, coe_filter, mem_filter, Set.mem_setOf_eq, mem_coe]
    refine ⟨hT.1, sdiff_subset, ?_⟩
    rw [card_sdiff_of_subset (map_sub v T), card_map, hT.2, hv]
  · intro u hu
    simp only [lvlF, coe_filter, mem_filter, Set.mem_setOf_eq, mem_coe] at hu
    simp only [coe_filter, mem_slice, compl, mem_filter, mem_univ, true_and, mem_coe,
      Set.mem_setOf_eq]
    have hm : ((v \ u).subtype (· ∈ v)).map (Function.Embedding.subtype _) = v \ u :=
      subtype_map_of_mem (fun x hx => (mem_sdiff.mp hx).1)
    refine ⟨by rw [hm, Finset.sdiff_sdiff_eq_self hu.2.1]; exact hu.1, ?_⟩
    rw [card_subtype, filter_true_of_mem (fun x hx => (mem_sdiff.mp hx).1),
      card_sdiff_of_subset hu.2.1, hu.2.2, hv]; omega
  · intro T _
    simp only
    apply map_injective (Function.Embedding.subtype (· ∈ v))
    rw [subtype_map_of_mem (fun x hx => (mem_sdiff.mp hx).1), Finset.sdiff_sdiff_eq_self (map_sub v T)]
  · intro u hu
    simp only [lvlF, coe_filter, mem_filter, Set.mem_setOf_eq, mem_coe] at hu
    simp only
    rw [subtype_map_of_mem (fun x hx => (mem_sdiff.mp hx).1), Finset.sdiff_sdiff_eq_self hu.2.1]

lemma pr_compl (F : Finset (Finset α)) {v : Finset α} {b k : ℕ} (hv : #v = b) (hkb : k ≤ b) :
    AntichainCut.pr (compl F v) k = (#(lvlF F v (b - k)) : ℝ) / (b.choose k : ℝ) := by
  unfold AntichainCut.pr
  rw [card_compl_slice F hv hkb, Fintype.card_coe, hv]

/-- **The random-cut lemma on the past of `v` (C8).** For cut levels `Js ⊆ [1, R]`, `R ≤ b`,
`Σ_{J ∈ Js} p_J (1 - p_J) ≤ (R + #Js) η`, where `p_J = P(Y_J | X_b = v)` and
`η = 1 - P(Y_0 | X_b = v)` is the chance that the past of `v` misses `F`. -/
theorem cut_on_chain {b R : ℕ} {v : Finset α} (hv : #v = b) (F : Finset (Finset α))
    (hF : IsAntichain (· ⊆ ·) (F : Set (Finset α))) (hRb : R ≤ b) (Js : Finset ℕ)
    (hJs : Js ⊆ Icc 1 R) :
    ∑ J ∈ Js, ((#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
        pre τ b = v ∧ ∃ k ∈ Icc J b, pre τ (b - k) ∈ F)) : ℝ) /
        #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v))) *
      (1 - (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
        pre τ b = v ∧ ∃ k ∈ Icc J b, pre τ (b - k) ∈ F)) : ℝ) /
        #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v))) ≤
      (R + #Js) * (1 - (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
        pre τ b = v ∧ ∃ k ∈ Icc 0 b, pre τ (b - k) ∈ F)) : ℝ) /
        #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v))) := by
  set G := compl F v with hG
  have hGa := compl_antichain F v hF
  have hcardβ : Fintype.card {x // x ∈ v} = b := by rw [Fintype.card_coe, hv]
  -- p_J in terms of G
  have hsumIcc : ∀ J, 1 ≤ J → J ≤ b + 1 →
      ∑ k ∈ Icc J b, (#(lvlF F v (b - k)) : ℝ) / (b.choose k : ℝ) =
        (1 - AntichainCut.miss G) - AntichainCut.hit G (J - 1) := by
    intro J hJ1 hJb
    unfold AntichainCut.miss AntichainCut.hit
    rw [hcardβ, show J - 1 + 1 = J by omega]
    have hsplit := sum_range_add_sum_Ico (fun k => AntichainCut.pr G k) hJb
    have hIco : Icc J b = Ico J (b + 1) := by
      ext k; simp only [mem_Icc, mem_Ico]; omega
    rw [hIco]
    have hpr : ∀ k ∈ Ico J (b + 1), (#(lvlF F v (b - k)) : ℝ) / (b.choose k : ℝ) =
        AntichainCut.pr G k := by
      intro k hk; rw [pr_compl F hv (by simp only [mem_Ico] at hk; omega)]
    rw [sum_congr rfl hpr]
    linarith
  have hmiss : (1 : ℝ) - ∑ k ∈ Icc 0 b, (#(lvlF F v (b - k)) : ℝ) / (b.choose k : ℝ) =
      AntichainCut.miss G := by
    unfold AntichainCut.miss
    rw [hcardβ]
    have hIcc : Icc 0 b = range (b + 1) := by ext k; simp only [mem_Icc, mem_range]; omega
    rw [hIcc]
    congr 1
    apply sum_congr rfl; intro k hk
    rw [pr_compl F hv (by simp only [mem_range] at hk; omega)]
  rw [hit_prob hv F hF, hmiss]
  have hpJ : ∀ J ∈ Js, (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
      pre τ b = v ∧ ∃ k ∈ Icc J b, pre τ (b - k) ∈ F)) : ℝ) /
      #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v)) =
      (1 - AntichainCut.miss G) - AntichainCut.hit G (J - 1) := by
    intro J hJ
    have := hJs hJ
    rw [mem_Icc] at this
    rw [hit_prob hv F hF, hsumIcc J this.1 (by omega)]
  rw [sum_congr rfl (fun J hJ => by rw [hpJ J hJ])]
  -- reindex the cuts by j = J - 1
  have hinj : Set.InjOn (fun J => J - 1) (Js : Set ℕ) := by
    intro J₁ h₁ J₂ h₂ he
    have a1 := hJs (mem_coe.mp h₁); have a2 := hJs (mem_coe.mp h₂)
    rw [mem_Icc] at a1 a2
    simp only at he; omega
  have hcuts : Js.image (fun J => J - 1) ⊆ range R := by
    intro j hj
    rw [mem_image] at hj
    obtain ⟨J, hJ, rfl⟩ := hj
    have := hJs hJ; rw [mem_Icc] at this
    rw [mem_range]; omega
  have hcv := AntichainCut.cut_variance G hGa R (by rw [hcardβ]; exact hRb) _ hcuts
  rw [sum_image (fun J₁ h₁ J₂ h₂ he => hinj h₁ h₂ he), card_image_of_injOn hinj] at hcv
  calc ∑ J ∈ Js, ((1 - AntichainCut.miss G) - AntichainCut.hit G (J - 1)) *
        (1 - ((1 - AntichainCut.miss G) - AntichainCut.hit G (J - 1)))
      = ∑ J ∈ Js, (1 - AntichainCut.miss G - AntichainCut.hit G (J - 1)) *
          (AntichainCut.miss G + AntichainCut.hit G (J - 1)) := by
        apply sum_congr rfl; intro J _; ring
    _ ≤ (R + #Js) * AntichainCut.miss G := hcv

/-- **The cleanup comparison (C8).** Bernoulli variances of two events whose probabilities differ by at
most `ξ` differ by at most `ξ`: in a pool the deleted sites change the bit with probability `≤ ξ(v)`. -/
lemma var_compare {p q ξ : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (h : |p - q| ≤ ξ) : p * (1 - p) ≤ q * (1 - q) + ξ := by
  have h1 : |1 - p - q| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have : p * (1 - p) - q * (1 - q) = (p - q) * (1 - p - q) := by ring
  have h2 : |(p - q) * (1 - p - q)| ≤ ξ := by
    rw [abs_mul]
    calc |p - q| * |1 - p - q| ≤ ξ * 1 :=
          mul_le_mul h h1 (abs_nonneg _) (le_trans (abs_nonneg _) h)
      _ = ξ := mul_one ξ
  have h3 := le_abs_self ((p - q) * (1 - p - q))
  linarith

end CutOnChain

