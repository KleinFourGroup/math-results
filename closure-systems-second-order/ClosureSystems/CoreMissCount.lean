import Mathlib

/-! A missed sample of j cores and a good extra core form a (j+1)-set
with exactly one good core. This bounds the fraction of missed windows
even when the set of good cores is empty. -/
open Finset
open scoped Classical
namespace CoreMissCount
variable {V : Type*} [DecidableEq V]

def missed (S G : Finset V) (j : ℕ) := (S \ G).powersetCard j

lemma extend (S G : Finset V) (sub : G ⊆ S) (j : ℕ) :
    #G * #(missed S G j) ≤ (#S).choose (j+1) := by
  rw [← card_product,← card_powersetCard]
  apply card_le_card_of_injOn (fun p : V × Finset V => insert p.1 p.2)
  · intro p hp
    obtain ⟨pg,pm⟩ := mem_product.mp hp
    obtain ⟨ss,sz⟩ := mem_powersetCard.mp pm
    have outside : p.1∉p.2 := fun h => (mem_sdiff.mp (ss h)).2 pg
    exact mem_powersetCard.mpr ⟨insert_subset (sub pg) (ss.trans sdiff_subset),
      by rw [card_insert_of_notMem outside,sz]⟩
  · intro p hp q hq eq
    obtain ⟨pg,pm⟩ := mem_product.mp hp
    obtain ⟨qg,qm⟩ := mem_product.mp hq
    have pn (x) (h : x∈p.2) : x∉G := (mem_sdiff.mp ((mem_powersetCard.mp pm).1 h)).2
    have qn (x) (h : x∈q.2) : x∉G := (mem_sdiff.mp ((mem_powersetCard.mp qm).1 h)).2
    change insert p.1 p.2 = insert q.1 q.2 at eq
    have mem : p.1∈insert q.1 q.2 := by rw [← eq]; exact mem_insert_self ..
    have fst : p.1=q.1 := (mem_insert.mp mem).resolve_right (fun h => qn _ h pg)
    apply Prod.ext fst
    have e := congrArg (fun A : Finset V => A.erase p.1) eq
    rw [erase_insert (fun h => pn _ h pg),fst,erase_insert (fun h => qn _ h qg)] at e
    exact e

noncomputable def probability (S G : Finset V) (j : ℕ) : ℝ :=
  (#(missed S G j):ℝ)/((#S).choose j:ℝ)

lemma le_one (S G : Finset V) (j : ℕ) : probability S G j ≤ 1 := by
  have bd : #(missed S G j) ≤ (#S).choose j := by
    rw [← card_powersetCard]
    exact card_le_card (powersetCard_mono sdiff_subset)
  unfold probability
  by_cases zero : (#S).choose j=0
  · simp [zero]
  · exact (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero zero)).mpr (by exact_mod_cast bd)

theorem weighted (S G : Finset V) (sub : G⊆S) (j : ℕ) :
    (#G:ℝ)*probability S G j ≤ (#S:ℝ)/(j+1) := by
  have cnt := extend S G sub j
  have id := Nat.choose_succ_right_eq (#S) j
  have step : (#G*#(missed S G j))*(j+1) ≤ (#S).choose j*#S := by
    apply (Nat.mul_le_mul_right (j+1) cnt).trans
    rw [id]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  unfold probability
  by_cases zero : (#S).choose j=0
  · simp [zero]; positivity
  · have p : (0:ℝ)<(#S).choose j := by exact_mod_cast Nat.pos_of_ne_zero zero
    rw [← mul_div_assoc,div_le_div_iff₀ p (by positivity)]
    simpa [mul_comm] using (show (#G:ℝ)*#(missed S G j)*((j:ℝ)+1) ≤ ((#S).choose j:ℝ)*#S by exact_mod_cast step)

end CoreMissCount
