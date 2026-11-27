import ClosureSystems.WindowHubLeaves

/-! The pointwise prices in the conditional row estimate. The entries z
are the original incidence weights multiplied by r/s inside this window. -/
open Finset Real WindowHubLeaves
open scoped Classical
namespace WindowLeafPrices
variable {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]

noncomputable def inHub (z : P → Q → ℝ) (H : Finset P) (q : Q) := ∑ p ∈ H, z p q
noncomputable def weight (z : P → Q → ℝ) (slack : Q → ℝ) (q : Q) := slack q+∑ p, z p q
noncomputable def retained (z : P → Q → ℝ) (H : Finset P) (η : ℝ) (q : Q) :=
  if (leaves z H q).Nonempty then η*inHub z H q else 0
noncomputable def price (z : P → Q → ℝ) (H : Finset P) (slack : Q → ℝ) (η : ℝ) (q : Q) :=
  if weight z slack q < 1/2 then weight z slack q
  else slack q+inHub z H q-retained z H η q

lemma splitColumn (z : P → Q → ℝ) (hz : ∀ p q, 0 ≤ z p q) (H : Finset P) (q : Q) :
    (∑ p, z p q)=inHub z H q+∑ p ∈ leaves z H q, z p q := by
  rw [← sum_filter_add_sum_filter_not (s := univ) (fun p => p∈H) (fun p => z p q)]
  have eq : univ.filter (fun p => p∈H)=H := by ext; simp
  rw [eq]; unfold inHub
  apply congrArg (_ + ·)
  symm
  apply sum_subset (fun p hp => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2.1⟩)
  intro p hp miss
  have ph := (mem_filter.mp hp).2
  by_contra ne
  exact miss (mem_filter.mpr ⟨mem_univ _,ph,lt_of_le_of_ne (hz p q) (Ne.symm ne)⟩)

theorem prices (z : P → Q → ℝ) (H : Finset P) (slack : Q → ℝ) (d : ℕ)
    {η C B : ℝ} (hz : ∀ p q, 0 ≤ z p q) (entry : ∀ p q, z p q≤C)
    (col : ∀ q, (∑ p, z p q)≤B) (hs : ∀ q, 0 ≤ slack q)
    (he : 0 ≤ η) (he1 : η≤1) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (scale : C*d+η*B≤1/4) (q : Q) :
    0 ≤ price z H slack η q ∧ price z H slack η q ≤ weight z slack q ∧
    (q ∉ large z H d → weight z slack q/2 ≤ price z H slack η q) ∧
    4*(weight z slack q-price z H slack η q) ≤ 4*(C+η*B)*#(leaves z H q) := by
  let L := leaves z H q
  let h := inHub z H q
  have hn : 0 ≤ h := sum_nonneg (fun p _ => hz p q)
  have sn : 0 ≤ ∑ p ∈ L, z p q := sum_nonneg (fun p _ => hz p q)
  have cap := sum_le_sum (s := L) (fun p _ => entry p q)
  simp only [sum_const,nsmul_eq_mul] at cap
  have split : (∑ p, z p q)=h+∑ p ∈ L, z p q := splitColumn z hz H q
  have hcap : h≤B := by linarith only [col q,split,sn]
  have v : weight z slack q=slack q+h+∑ p ∈ L, z p q := by unfold weight; rw [split]; ring
  have vn : 0 ≤ weight z slack q := by rw [v]; linarith only [hn,sn,hs q]
  have en : 0 ≤ C+η*B := by positivity
  by_cases bad : weight z slack q < 1/2
  · rw [price,if_pos bad]; refine ⟨vn,le_rfl,fun _ => by linarith,?_⟩
    have natural : 0 ≤ (#L:ℝ) := by positivity
    nlinarith [mul_nonneg en natural]
  rw [price,if_neg bad]
  by_cases non : L.Nonempty
  · have reserve : retained z H η q=η*h := if_pos non
    rw [reserve]
    have fee := mul_le_mul_of_nonneg_left hcap he
    have left := mul_le_mul_of_nonneg_right he1 hn
    have one : (1:ℝ)≤#L := by exact_mod_cast card_pos.mpr non
    refine ⟨by dsimp [h] at *; linarith only [left,hs q],by linarith only [v,sn,mul_nonneg he hn],?_,?_⟩
    · intro sm
      have lc : (#L:ℝ)≤d := by
        have lt : #L < d := by simpa [large,L] using sm
        exact_mod_cast lt.le
      linarith only [v,cap,fee,mul_le_mul_of_nonneg_left lc hC,scale,le_of_not_gt bad,
        mul_comm C (#L:ℝ)]
    · change _ ≤ 4*(C+η*B)*(#L:ℝ)
      nlinarith only [v,cap,fee,mul_le_mul_of_nonneg_left one (mul_nonneg he hB),mul_comm C (#L:ℝ)]
  · have zero : L=∅ := not_nonempty_iff_eq_empty.mp non
    have reserve : retained z H η q=0 := if_neg non
    rw [reserve,sub_zero]
    rw [zero,sum_empty,add_zero] at v
    change 0 ≤ slack q+h ∧ slack q+h≤_ ∧ (_ → _ ≤ slack q+h) ∧ 4*(_-(slack q+h))≤_
    rw [← v]; refine ⟨vn,le_rfl,fun _ => by linarith,?_⟩
    rw [sub_self,mul_zero]; exact mul_nonneg (by positivity) (by positivity)

end WindowLeafPrices
