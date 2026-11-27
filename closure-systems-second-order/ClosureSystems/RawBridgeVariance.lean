import ClosureSystems.SoftEndpointBridge

/-! # The bridge with its unrelaxed Bernoulli variance

At a fixed early cutoff J, an eligible bit has its genuine conditional mean
p_J at X_b. This version leaves p_J(1−p_J) inside the original endpoint
average. It can therefore take a different bound at good and bad pivots.
-/
open Finset ChainModel StoppedDyadCharge AcquiredPointLift ChangingWitnesses
open PivotInstance PivotStar PivotCut PivotPool SoftEndpointBridge
open scoped Classical
namespace RawBridgeVariance
variable {α : Type*} [Fintype α] [DecidableEq α]

noncomputable def var (p : ℝ) := p*(1-p)

noncomputable def charge (C : Family α) (lab : Finset α → Option α) (b J : ℕ)
    (K : ℝ) (v w : Finset α) : ℝ := K * ∑ x ∈ w \ v, var (pJ (F C lab x) b J v) + g C lab v

theorem one_site (C : Family α) (lab : Finset α → Option α) (name : Finset α → α)
    (hname : ∀ u ∈ C, lab u=some (name u) ∧ name u ∉ u) {lo a₀ b s t J : ℕ}
    {w : Finset α} (hw : #w=t) (hbt : b<t) (hd : 3 ≤ t-b) (hs : 1 ≤ s) (hJ : s ≤ J)
    (hJa : J+a₀ ≤ b) (half : t-lo ≤ 2*(t-b)) {μ ε : ℝ} (hμ : 0<μ) (hε : 0<ε) :
    count (fun τ => pre τ t=w ∧ ∃ a ∈ Icc lo a₀, pre τ a ∈ C) / count (fun τ => pre τ t=w) ≤
      2*(8*(((t-b:ℕ):ℝ)/(t:ℝ)) + ε*μ + 16/(ε*μ)*
        ((∑ D ∈ powersetCard (t-b) w, charge C lab b J (((t-b-1+s:ℕ):ℝ)/(s:ℝ)) (w\D) w) /
          (t.choose (t-b):ℝ))) +
      count (fun τ => pre τ t=w ∧ missed C name lo a₀ t (pre τ)) / count (fun τ => pre τ t=w) := by
  let S := keep C name w
  let E := early S lab lo a₀ b
  let ψ (x : α) := bit (F C lab x) b J
  let K := (((t-b-1+s:ℕ):ℝ)/(s:ℝ))
  let N := count (fun τ => pre τ t=w)
  have npos : 0<N := site_positive hw
  have bridge := gap_le_two_early S lab (a₀ := a₀) hw (by omega) hbt half (by
    intro u hu _ _ _
    obtain ⟨hc,hx⟩ := mem_filter.mp hu
    exact ⟨name u,(hname u hc).1,hx,(hname u hc).2⟩)
  have br : count (fun τ => pre τ t=w ∧ ∃ a ∈ Icc lo a₀, pre τ a ∈ S) ≤
      2*count (fun τ => pre τ t=w ∧ E (pre τ)) := by unfold count; exact_mod_cast bridge
  have cover := gap_cover C name lo a₀ t w
  have p0 (x : α) (f : Path α) : 0 ≤ ψ x f := by unfold ψ bit; split_ifs <;> norm_num
  have hE (τ : Ordering α) (_ : pre τ t=w) (he : E (pre τ)) : 1 ≤ ∑ x ∈ w\pre τ b, ψ x (pre τ) := by
    obtain ⟨a,ha,hu,y,hy,hyb⟩ := he
    obtain ⟨hc,hy'⟩ := mem_filter.mp hu
    have heq := Option.some.inj ((hname _ hc).1.symm.trans hy)
    have hab := (mem_Icc.mp ha).2
    have one : ψ y (pre τ)=1 := by
      unfold ψ bit; split_ifs with hit
      · rfl
      exfalso; apply hit
      exact ⟨b-a,mem_Icc.mpr ⟨by omega,by omega⟩,by rw [show b-(b-a)=a by omega]; exact mem_filter.mpr ⟨hc,hy⟩⟩
    exact one ▸ single_le_sum (fun x _ => p0 x (pre τ)) (mem_sdiff.mpr ⟨heq ▸ hy',hyb⟩)
  have star := pivot_star ψ E (g C lab) (c := b-s) hw hbt.le hd (by omega) p0
    (fun x f => by unfold ψ bit; split_ifs <;> norm_num) (g_nonneg C lab)
    (fun x f g' he => bit_dep _ (by omega) f g' he) hE
    (fun τ _ => (bits_le_W C lab τ).trans (card_W_le C lab _)) hμ hε
  rw [show b-(b-s)=s by omega] at star
  have eq : K*∑ x ∈ w, (∑ D ∈ powersetCard (t-b) w, var (fx ψ b t w x D)) / (t.choose (t-b):ℝ) +
      HyperPairs.ex (t-b) (fun D : Finset w => g C lab (w\emb w D)) =
      (∑ D ∈ powersetCard (t-b) w, charge C lab b J K (w\D) w) / (t.choose (t-b):ℝ) := by
    unfold HyperPairs.ex
    rw [sum_lev_eq w (t-b) (fun D => g C lab (w\D)),Fintype.card_coe,hw,← sum_div,
      sum_comm (s := w) (t := powersetCard (t-b) w),← mul_div_assoc,← add_div,mul_sum,← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro D hD
    have sub := (mem_powersetCard.mp hD).1
    unfold charge
    rw [Finset.sdiff_sdiff_eq_self sub]
    congr 2
    calc
      _ = ∑ x ∈ w, if x ∈ D then var (pJ (F C lab x) b J (w\D)) else 0 := by
        apply sum_congr rfl
        intro x _
        by_cases h : x ∈ D
        · simp only [h, ↓reduceIte]; exact congrArg var (fx_bit (F C lab) hw hbt.le hD h)
        · simp [h,fx,var]
      _ = _ := by rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub]
  change count (fun τ => pre τ t=w ∧ E (pre τ))/N ≤ 8*(((t-b:ℕ):ℝ)/(t:ℝ)) + ε*μ + 16/(ε*μ)*_ at star
  rw [← eq]
  have combined := cover.trans (add_le_add br le_rfl)
  have finish := div_le_div_of_nonneg_right combined npos.le
  rw [add_div,mul_div_assoc] at finish
  exact finish.trans (add_le_add (mul_le_mul_of_nonneg_left star (by norm_num)) le_rfl)

end RawBridgeVariance
