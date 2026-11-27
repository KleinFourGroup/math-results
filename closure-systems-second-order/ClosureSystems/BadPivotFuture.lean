import ClosureSystems.NestedWitnessVariance

/-! # Buying a positive past bit at a pivot with many future hits

If half the suffixes from a pivot hit the pool and at most one sixth acquire
a specified outside label by the block end, at least one third hit while
still omitting it. This remains true after each event of the past and after
averaging over any collection of these pivots.
-/
open Finset ChainModel StoppedDyadCharge AcquiredPointLift ChangingWitnesses
open scoped Classical
namespace BadPivotFuture
variable {α : Type*} [Fintype α] [DecidableEq α]

def hit (C : Family α) (b H : ℕ) (f : Path α) := ∃ i ∈ Ioc b H, f i ∈ C

def bad (C : Family α) (b H : ℕ) (v : Finset α) :=
  (1/2:ℝ)*count (fun τ => pre τ b=v) ≤ count (fun τ => pre τ b=v ∧ hit C b H (pre τ))

lemma point_at_end {v : Finset α} {x : α} {b H : ℕ} (hv : #v=b) (hx : x ∉ v)
    (hb : b < H) (hH : H ≤ Fintype.card α) :
    count (fun τ => pre τ b=v ∧ x ∈ pre τ H) =
      ((H-b:ℕ):ℝ)/((Fintype.card α-b:ℕ):ℝ)*count (fun τ => pre τ b=v) := by
  have h := insertion_law hv hx hb hH (fun _ => True) (fun _ _ _ => Iff.rfl)
  have hs : 0 < count (fun τ => pre τ (b+1)=insert x v) := site_positive (by rw [card_insert_of_notMem hx,hv])
  simp only [and_true, div_self hs.ne', mul_one] at h
  exact (div_eq_iff (site_positive hv).ne').mp h

lemma hit_omit {C : Family α} {v : Finset α} {x : α} {b H : ℕ} (hv : #v=b)
    (hx : x ∉ v) (hb : b<H) (hH : H ≤ Fintype.card α) (hroom : 6*(H-b) ≤ Fintype.card α-b)
    (hvbad : bad C b H v) :
    (1/3:ℝ)*count (fun τ => pre τ b=v) ≤
      count (fun τ => pre τ b=v ∧ hit C b H (pre τ) ∧ x ∉ pre τ H) := by
  have hD : 0 < ((Fintype.card α-b:ℕ):ℝ) := by exact_mod_cast (show 0 < Fintype.card α-b by omega)
  have small : ((H-b:ℕ):ℝ)/((Fintype.card α-b:ℕ):ℝ) ≤ 1/6 := by
    rw [div_le_div_iff₀ hD (by norm_num)]
    exact_mod_cast (show (H-b)*6 ≤ 1*(Fintype.card α-b) by omega)
  have bound := mul_le_mul_of_nonneg_right small (show 0 ≤ count (fun τ => pre τ b=v) by unfold count; positivity)
  rw [← point_at_end hv hx hb hH] at bound
  have hsub : univ.filter (fun τ : Ordering α => pre τ b=v ∧ hit C b H (pre τ)) ⊆
      (univ.filter (fun τ => pre τ b=v ∧ hit C b H (pre τ) ∧ x ∉ pre τ H)) ∪
       univ.filter (fun τ => pre τ b=v ∧ x ∈ pre τ H) := by
    intro τ hτ
    obtain ⟨hv',hh⟩ := (mem_filter.mp hτ).2
    by_cases h : x ∈ pre τ H
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hv',h⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hv',hh,h⟩)
  have en : count (fun τ => pre τ b=v ∧ hit C b H (pre τ)) ≤
      count (fun τ => pre τ b=v ∧ hit C b H (pre τ) ∧ x ∉ pre τ H) +
      count (fun τ => pre τ b=v ∧ x ∈ pre τ H) := by
    unfold count
    exact_mod_cast (card_le_card hsub).trans (card_union_le ..)
  unfold bad at hvbad
  linarith

lemma conditional (V : Family α) (P Q : Path α → Prop) [DecidablePred P] [DecidablePred Q]
    {b : ℕ} (hp : Past P b) (hq : Future Q b) (hv : ∀ v ∈ V, #v=b)
    (good : ∀ v ∈ V, (1/3:ℝ)*count (fun τ => pre τ b=v) ≤ count (fun τ => pre τ b=v ∧ Q (pre τ))) :
    count (fun τ => pre τ b ∈ V ∧ P (pre τ)) ≤
      3*count (fun τ => pre τ b ∈ V ∧ P (pre τ) ∧ Q (pre τ)) := by
  rw [sum_sites V b _ (fun _ h => h.1), sum_sites V b _ (fun _ h => h.1), mul_sum]
  apply sum_le_sum
  intro v hV
  have hpos := site_positive (hv v hV)
  have step : (1/3:ℝ) ≤ count (fun τ => pre τ b=v ∧ Q (pre τ))/count (fun τ => pre τ b=v) :=
    (le_div_iff₀ hpos).mpr (good v hV)
  rw [count_congr (fun τ => pre τ b=v ∧ pre τ b ∈ V ∧ P (pre τ)) (fun τ => pre τ b=v ∧ P (pre τ)) (fun τ => by
    constructor
    · exact fun h => ⟨h.1,h.2.2⟩
    · exact fun h => ⟨h.1,h.1 ▸ hV,h.2⟩),
    count_congr (fun τ => pre τ b=v ∧ pre τ b ∈ V ∧ P (pre τ) ∧ Q (pre τ)) (fun τ => pre τ b=v ∧ P (pre τ) ∧ Q (pre τ)) (fun τ => by
      constructor
      · exact fun h => ⟨h.1,h.2.2⟩
      · exact fun h => ⟨h.1,h.1 ▸ hV,h.2⟩), history_factor (hv v hV) P Q hp hq]
  linarith [mul_le_mul_of_nonneg_left step (show 0 ≤ count (fun τ => pre τ b=v ∧ P (pre τ)) by unfold count; positivity)]

omit [Fintype α] [DecidableEq α] in
lemma omit_future (C : Family α) {b H : ℕ} (hb : b ≤ H) (x : α) :
    Future (fun f => hit C b H f ∧ x ∉ f H) b := by
  intro f g e
  constructor <;> rintro ⟨⟨i,hi,hh⟩,hx⟩
  · exact ⟨⟨i,hi,(e i (mem_Ioc.mp hi).1.le) ▸ hh⟩,(e H hb) ▸ hx⟩
  · exact ⟨⟨i,hi,(e i (mem_Ioc.mp hi).1.le).symm ▸ hh⟩,(e H hb).symm ▸ hx⟩

end BadPivotFuture
