import ClosureSystems.BadPivotBits

/-! # The empty-past charge at those pivots with a small return chance

The variance sum for an outside label x only charges an endpoint w when
x belongs to w. Keeping that test gives the extra factor z/(m−b) at once.
All good pivots together can use at most twice the total empty-chain mass.
-/
open Finset ChainModel StoppedDyadCharge AcquiredPointLift ChangingWitnesses BadPivotFuture
open scoped Classical
namespace GoodPivotCredit
variable {α : Type*} [Fintype α] [DecidableEq α]

def emptyPast (C : Family α) (b : ℕ) (f : Path α) := ∀ i ∈ Icc 0 b, f i ∉ C

lemma good_mass (C V : Family α) {b H : ℕ} (hb : b ≤ H) (hv : ∀ v ∈ V, #v=b)
    (good : ∀ v ∈ V, ¬bad C b H v) :
    ∑ v ∈ V, count (fun τ => pre τ b=v ∧ emptyPast C b (pre τ)) ≤
      2*count (fun τ => emptyPast C H (pre τ)) := by
  have protect (v : Finset α) (hV : v ∈ V) :
      #(univ.filter (fun τ : Ordering α => pre τ b=v)) ≤ 2 *
        #(univ.filter (fun τ : Ordering α => pre τ b=v ∧ ∀ i ∈ Ioc b H, pre τ i ∉ C)) := by
    let S := univ.filter (fun τ : Ordering α => pre τ b=v)
    have sep := card_filter_add_card_filter_not (s := S) (fun τ => hit C b H (pre τ))
    have nohit (τ : Ordering α) : ¬hit C b H (pre τ) ↔ ∀ i ∈ Ioc b H, pre τ i ∉ C := by simp [hit]
    simp only [S,filter_filter,nohit] at sep
    have small := lt_of_not_ge (good v hV)
    unfold count at small
    have split : ((#(univ.filter (fun τ : Ordering α => pre τ b=v ∧ hit C b H (pre τ)))):ℝ) +
        (#(univ.filter (fun τ : Ordering α => pre τ b=v ∧ ∀ i ∈ Ioc b H, pre τ i ∉ C)):ℝ) =
        (#(univ.filter (fun τ : Ordering α => pre τ b=v)):ℝ) := by exact_mod_cast sep
    exact_mod_cast (show (#(univ.filter (fun τ : Ordering α => pre τ b=v)):ℝ) ≤
      2*(#(univ.filter (fun τ : Ordering α => pre τ b=v ∧ ∀ i ∈ Ioc b H, pre τ i ∉ C)):ℝ) by linarith)
  have total := PoolChain.no_hit_pivot C V (lo := 0) (Nat.zero_le _) hb hv protect
  unfold count emptyPast
  norm_cast
  convert total using 1
  · apply sum_congr rfl
    intro v _
    congr 1
    ext τ; simp
  · congr 1
    apply congrArg card
    ext τ; simp

theorem dyad (C V : Family α) (x : Finset α → α) {b z t₁ t₂ H : ℕ}
    (hv : ∀ v ∈ V, #v=b) (hx : ∀ v ∈ V, x v ∉ v) (good : ∀ v ∈ V, ¬bad C b H v)
    (hz : 0<z) (hb : b<t₁) (ht : t₁≤t₂) (hH : t₂≤H) (hground : H ≤ Fintype.card α)
    (width : t₂-b ≤ 2*z) {r : ℝ} (hr : r<1) (ret : Returns C 0 H r) :
    (∑ v ∈ V, ∑ t ∈ Icc t₁ t₂, (Fintype.card α:ℝ)/(z:ℝ)^2 *
      count (fun τ => pre τ b=v ∧ emptyPast C b (pre τ) ∧ x v ∈ pre τ t ∧ pre τ t ∈ C)) ≤
    4*(Fintype.card α:ℝ)/((Fintype.card α-b:ℕ):ℝ)/(1-r)/(z:ℝ) *
      count (fun τ => emptyPast C H (pre τ)) := by
  let p (v : Finset α) := count (fun τ => pre τ b=v ∧ emptyPast C b (pre τ))
  let c := 2*(Fintype.card α:ℝ)/((Fintype.card α-b:ℕ):ℝ)/(1-r)/(z:ℝ)
  have hz' : (0:ℝ) < z := by exact_mod_cast hz
  have hs : 0<1-r := by linarith
  have hcoef : 0≤c := by unfold c; positivity
  have mempty := good_mass C V (b := b) (H := H) (by omega) hv good
  have per (v : Finset α) (hV : v ∈ V) :
      ∑ t ∈ Icc t₁ t₂, (Fintype.card α:ℝ)/(z:ℝ)^2 *
        count (fun τ => pre τ b=v ∧ emptyPast C b (pre τ) ∧ x v ∈ pre τ t ∧ pre τ t ∈ C) ≤ c*p v := by
    let S := insert (x v) v
    have rankS : #S=b+(1+0) := by simp [S,hx v hV,hv v hV]
    have charge := stopped_charge C (subset_insert (x v) v) (hv v hV) rankS (lo := t₁) (H := t₂)
      (by omega) (hH.trans hground) (emptyPast C b) (fun f g e => by
        unfold emptyPast; exact forall_congr' (fun i => forall_congr' (fun hi => by rw [e i (mem_Icc.mp hi).2])))
      (fun _ => z) (L := z) (fun t ht => ⟨hz,by have := (mem_Icc.mp ht).2; omega,le_rfl⟩)
      hr (fun q hq _ hq₂ => by
        apply (show count (fun τ => pre τ #q=q ∧ ∃ i ∈ Ioc #q t₂, pre τ i ∈ C) ≤
          count (fun τ => pre τ #q=q ∧ ∃ i ∈ Ioc #q H, pre τ i ∈ C) from ?_).trans (ret q hq (Nat.zero_le _) (hq₂.trans hH))
        unfold count; apply Nat.cast_le.mpr; apply card_le_card
        intro τ hh
        obtain ⟨hv',i,hi,hc⟩ := (mem_filter.mp hh).2
        exact mem_filter.mpr ⟨mem_univ _,hv',i,mem_Ioc.mpr ⟨(mem_Ioc.mp hi).1,(mem_Ioc.mp hi).2.trans hH⟩,hc⟩)
    have eq (t : ℕ) (ht' : t ∈ Icc t₁ t₂) : count (fun τ => pre τ b=v ∧ emptyPast C b (pre τ) ∧
        S ⊆ pre τ t ∧ pre τ t ∈ C) = count (fun τ => pre τ b=v ∧ emptyPast C b (pre τ) ∧ x v ∈ pre τ t ∧ pre τ t ∈ C) := by
      apply count_congr
      intro τ
      constructor
      · exact fun h => ⟨h.1,h.2.1,h.2.2.1 (mem_insert_self ..),h.2.2.2⟩
      · exact fun h => ⟨h.1,h.2.1,insert_subset h.2.2.1 (h.1 ▸ PoolChain.pre_mono τ (by have := (mem_Icc.mp ht').1; omega)),h.2.2.2⟩
    simp only [pow_one,cap,Nat.add_zero,Nat.descFactorial_one,pow_zero,mul_one] at charge
    have pay := div_le_div_of_nonneg_right charge hz'.le
    rw [sum_div] at pay
    convert pay using 1
    · apply sum_congr rfl
      intro t ht'
      rw [← eq t ht']; ring
    · dsimp [c,p]; ring
  refine (sum_le_sum per).trans ?_
  rw [← mul_sum]
  calc
    _ ≤ c*(2*count (fun τ => emptyPast C H (pre τ))) := mul_le_mul_of_nonneg_left mempty hcoef
    _ = _ := by dsimp [c]; ring

end GoodPivotCredit
