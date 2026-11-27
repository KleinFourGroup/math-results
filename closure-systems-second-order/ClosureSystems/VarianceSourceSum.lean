import ClosureSystems.AcquiredWitnessCharge

/-! # Summing acquired labels over the actually visited sources

The source is a visited site of the original ordering. Its contribution is
weighted by that visit's probability. Thus a bound on the expected number
of visits pays for all possible sources, even if many labels coincide.
-/
open Finset ChainModel StoppedDyadCharge AcquiredPointLift ChangingWitnesses
open WitnessVarianceTail AcquiredWitnessCharge
open scoped Classical Nat
namespace VarianceSourceSum
variable {α : Type*} [Fintype α] [DecidableEq α]

def Acquired (C : Family α) (lab : Finset α → Option α) (B : Band α) (t : ℕ)
    (τ : Ordering α) : Prop :=
  pre τ t ∈ C ∧ 1 ≤ #(PivotPool.W C lab (pre τ (B.b t))) ∧
    ∃ a ≤ B.b t, pre τ a ∈ C ∧ ∃ x, lab (pre τ a) = some x ∧ x ∈ pre τ (B.b t)

lemma site_mass (C : Family α) {H : ℕ} (hH : H ≤ Fintype.card α)
    (ranks : ∀ u ∈ C, #u ≤ H) {r : ℝ} (hr : r < 1) (ret : Returns C 0 H r) :
    ∑ u ∈ C, count (fun τ => pre τ #u = u) ≤ ((Fintype.card α)! : ℝ)/(1-r) := by
  have pos : (0:ℝ) < ((Fintype.card α)! : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have visits := PoolChain.mean_visits C (lo := 0) hH hr ret
  rw [← sum_div, div_le_iff₀ pos] at visits
  have fibre (t : ℕ) (ht : t ∈ Icc 0 H) :
      ∑ u ∈ C.filter (fun u => #u=t), count (fun τ => pre τ #u = u) =
        count (fun τ => pre τ t ∈ C) := by
    symm
    rw [sum_sites (C.filter (fun u => #u=t)) t _ (fun τ h =>
      mem_filter.mpr ⟨h, card_pre τ ((mem_Icc.mp ht).2.trans hH)⟩)]
    apply sum_congr rfl
    intro u hu
    obtain ⟨hc,hut⟩ := mem_filter.mp hu
    rw [hut]
    apply count_congr
    intro τ
    exact ⟨fun h => h.1, fun h => ⟨h,h ▸ hc⟩⟩
  rw [← sum_fiberwise_of_maps_to (fun u hu => mem_Icc.mpr ⟨Nat.zero_le _, ranks u hu⟩),
    sum_congr rfl fibre]
  simpa only [count, div_eq_mul_inv, one_mul, mul_comm] using visits

theorem source_sum (C : Family α) (lab : Finset α → Option α) (name : Finset α → α)
    (hname : ∀ u ∈ C, lab u = some (name u) ∧ name u ∉ u) (B : Band α)
    (ranks : ∀ u ∈ C, #u ≤ B.H) (room : B.H + B.q ≤ Fintype.card α)
    (scale : ∀ u ∈ C, ∀ t ∈ B.ts, #u < B.b t → B.b t - #u ≤ 2*B.z t)
    {r : ℝ} (hr : r < 1) (ret : Returns C 0 B.H r)
    {F : ℕ} (hF : ∀ p ∈ C, #(PoolChain.midExc C lab p) ≤ F) :
    ∑ t ∈ B.ts, (Fintype.card α : ℝ)/(B.z t : ℝ)^2 * count (Acquired C lab B t) ≤
      ((Fintype.card α)! : ℝ)/(1-r) * (2/(B.q:ℝ)) * priceBound B r F 1 0 := by
  let w (t : ℕ) := (Fintype.card α : ℝ)/(B.z t : ℝ)^2
  have hq : (0:ℝ) < (B.q:ℝ) := by exact_mod_cast B.qpos
  have hH : B.H ≤ Fintype.card α := by omega
  have hp : 0 ≤ priceBound B r F 1 0 := by
    unfold priceBound
    have hpos : 0 < 1-r := by linarith
    positivity
  have each (t : ℕ) (ht : t ∈ B.ts) :
      count (Acquired C lab B t) ≤ ∑ u ∈ C, if #u < B.b t then count (charged C lab B u (name u) t) else 0 := by
    have hc := StoppedEndpointCover.count_le_sum C (Acquired C lab B t) (fun _ => False)
      (fun u τ => #u < B.b t ∧ charged C lab B u (name u) t τ) (by
        intro τ h
        obtain ⟨hc,hw,a,ha,hu,x,hx,hacq⟩ := h
        have hb : B.b t ≤ Fintype.card α := by have := B.times t ht; omega
        have hcard := card_pre τ (ha.trans hb)
        obtain ⟨hn,hout⟩ := hname _ hu
        have he := Option.some.inj (hn.symm.trans hx)
        subst x
        have hlt : a < B.b t := by
          apply lt_of_le_of_ne ha
          intro heq; subst a; exact hout hacq
        exact Or.inr ⟨pre τ a, hu, by simpa only [hcard] using hlt, by rw [hcard], hacq, hc, hw⟩)
    apply hc.trans_eq
    rw [show count (fun _ : Ordering α => False) = 0 by simp [count], zero_add]
    apply sum_congr rfl
    intro u _
    by_cases h : #u < B.b t <;> simp [h, count]
  have src (u : Finset α) (hu : u ∈ C) :
      ∑ t ∈ B.ts, w t * (if #u < B.b t then count (charged C lab B u (name u) t) else 0) ≤
      count (fun τ => pre τ #u = u) * (2/(B.q:ℝ)) * priceBound B r F 1 0 := by
    have hs := ranks u hu
    have hden : (B.q:ℝ) ≤ ((Fintype.card α-#u : ℕ):ℝ) := by exact_mod_cast (show B.q ≤ Fintype.card α-#u by omega)
    simp only [mul_ite, mul_zero, ← sum_filter]
    apply (at_source C lab B (hname u hu).2 (by have := B.qpos; omega) (scale u hu) hr
      (fun a _ v hv _ hsize => ret v hv (Nat.zero_le _) hsize) hF).trans
    gcongr
    unfold count; positivity
  calc
    _ ≤ ∑ t ∈ B.ts, w t * ∑ u ∈ C, if #u < B.b t then count (charged C lab B u (name u) t) else 0 :=
      sum_le_sum (fun t ht => mul_le_mul_of_nonneg_left (each t ht) (by unfold w; positivity))
    _ = ∑ u ∈ C, ∑ t ∈ B.ts, w t * (if #u < B.b t then count (charged C lab B u (name u) t) else 0) := by
      simp only [mul_sum]; rw [sum_comm]
    _ ≤ ∑ u ∈ C, count (fun τ => pre τ #u = u) * (2/(B.q:ℝ)) * priceBound B r F 1 0 := sum_le_sum src
    _ ≤ _ := by rw [← sum_mul, ← sum_mul]; gcongr; exact site_mass C hH ranks hr ret

end VarianceSourceSum
