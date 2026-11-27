import ClosureSystems.WindowLeafPrices

/-! All directed disagreements assigned to a single lower site at most once
can be charged to heavy hub incidences at columns with an actual nonhub leaf. -/
open Finset Real WindowHubLeaves WindowLeafPrices
open scoped Classical
namespace MixedColumnReserve
variable {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq P]
noncomputable def high (z : P → Q → ℝ) (u : ℝ) (H : Finset P) (q : Q) :=
  H.filter (fun p => u ≤ z p q)
noncomputable def outside (z : P → Q → ℝ) (u : ℝ) (H : Finset P) (q : Q) :=
  univ.filter (fun p => p∉H ∧ u ≤ z p q)

theorem reserve (z : P → Q → ℝ) (u : ℝ) (hu : 0 < u) (H : Finset P)
    (hz : ∀ p q, 0 ≤ z p q) (s : ℕ) (width : ∀ q, #(univ.filter (fun p => 0 < z p q)) ≤ s)
    (bad : P → Finset P)
    (witness : ∀ p b, b∈bad p → ∃ q, u ≤ z p q ∧ u ≤ z b q ∧ (p∈H ↔ b∉H)) :
    u*(∑ p, (#(bad p):ℝ)) ≤ 2*s*(∑ q, if (leaves z H q).Nonempty then inHub z H q else 0) := by
  let A := high z u H
  let D := outside z u H
  let X := fun p q => if p∈A q then D q else ∅
  let Y := fun p q => if p∈D q then A q else ∅
  have bound (p : P) : #(bad p) ≤
      ∑ q, ((if p∈A q then #(D q) else 0)+(if p∈D q then #(A q) else 0)) := by
    have sub : bad p ⊆ univ.biUnion (fun q => X p q ∪ Y p q) := by
      intro b hp
      obtain ⟨q,hp,hb,op⟩ := witness p b hp
      refine mem_biUnion.mpr ⟨q,mem_univ q,?_⟩
      by_cases ph : p∈H
      · have ap : p∈A q := mem_filter.mpr ⟨ph,hp⟩
        have db : b∈D q := mem_filter.mpr ⟨mem_univ _,op.mp ph,hb⟩
        apply mem_union_left; simpa [X,ap] using db
      · have dp : p∈D q := mem_filter.mpr ⟨mem_univ _,ph,hp⟩
        have bh : b∈H := by by_contra no; exact ph (op.mpr no)
        have ab : b∈A q := mem_filter.mpr ⟨bh,hb⟩
        apply mem_union_right; simpa [Y,dp] using ab
    apply (card_le_card sub).trans (card_biUnion_le.trans ?_)
    apply sum_le_sum; intro q _
    apply (card_union_le _ _).trans_eq
    by_cases a : p∈A q <;> by_cases d : p∈D q <;> simp [X,Y,a,d]
  have pairs : (∑ p, #(bad p)) ≤ ∑ q, 2*#(A q)*#(D q) := by
    apply (sum_le_sum (fun p _ => bound p)).trans_eq
    rw [sum_comm]; apply sum_congr rfl; intro q _
    simp only [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul]
    have eq (U : Finset P) : univ.filter (fun p => p∈U)=U := by ext; simp
    rw [eq,eq]; simp only [Nat.cast_id]; ring
  have pay (q : Q) : u*(2*(#(A q):ℝ)*#(D q)) ≤
      2*s*(if (leaves z H q).Nonempty then inHub z H q else 0) := by
    have credit : (#(A q):ℝ)*u ≤ inHub z H q := by
      calc _ = ∑ _ ∈ A q, u := by simp
           _ ≤ ∑ p ∈ A q, z p q := sum_le_sum (fun p hp => (mem_filter.mp hp).2)
           _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun p _ _ => hz p q)
    have incl : D q ⊆ leaves z H q := by
      intro p hp; obtain ⟨_,ph,bg⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_univ _,ph,hu.trans_le bg⟩
    have number : #(D q) ≤ s := (card_le_card (show D q⊆univ.filter (fun p => 0 < z p q) from
      fun p hp => mem_filter.mpr ⟨mem_univ _,hu.trans_le (mem_filter.mp hp).2.2⟩)).trans (width q)
    by_cases non : (leaves z H q).Nonempty
    · rw [if_pos non]
      have hs : (#(D q):ℝ) ≤ s := by exact_mod_cast number
      have cc := mul_le_mul credit hs (by positivity : 0 ≤ (#(D q):ℝ))
        (sum_nonneg (s := H) (fun p _ => hz p q))
      linarith only [cc]
    · have de : D q=∅ := not_nonempty_iff_eq_empty.mp (fun e => non (e.mono incl))
      simp [de,non]
  have natcast : (∑ p, (#(bad p):ℝ)) ≤ ∑ q, 2*(#(A q):ℝ)*#(D q) := by exact_mod_cast pairs
  apply (mul_le_mul_of_nonneg_left natcast hu.le).trans
  rw [mul_sum,mul_sum]
  exact sum_le_sum (fun q _ => pay q)

end MixedColumnReserve
