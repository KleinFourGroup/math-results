import ClosureSystems.WindowMatchingBudget
import ClosureSystems.WindowHubLeaves
import ClosureSystems.FacetSampleCores

/-! In an arbitrary actual Boolean window, a set of positive nonhub
facets is linear in its upper site. The matching cost is uniform in the mask. -/
open Finset Real WindowHubLeaves LeafMatchingCount
open scoped Classical
namespace BooleanLeafMatching
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (P Q : Finset (Finset α)) (z : P → Q → ℝ)

theorem linear {a : ℕ} (rp : ∀ p∈P, #p=a+1) (rq : ∀ q∈Q, #q=a+2)
    (edge : ∀ p q, 0 < z p q → p.val⊆q.val) (H : Finset P) (q t : Q) (ne : q≠t) :
    #(leaves z H q ∩ leaves z H t) ≤ 1 := by
  apply card_le_one.mpr; intro p hp b hb
  by_contra neq
  have join (s : Q) (x : p∈leaves z H s) (y : b∈leaves z H s) : p.val∪b.val=s.val :=
    (FacetPartnerCores.fields (rp _ p.property) (rp _ b.property) (rq _ s.property)
      (fun eq => neq (Subtype.ext eq)) (edge _ _ (mem_filter.mp x).2.2) (edge _ _ (mem_filter.mp y).2.2)).1
  exact ne (Subtype.ext ((join q (mem_inter.mp hp).1 (mem_inter.mp hb).1).symm.trans
    (join t (mem_inter.mp hp).2 (mem_inter.mp hb).2)))

noncomputable def fee (v a d : ℕ) : ℝ :=
  (2*(v:ℝ)/a+1)*log 2+(4*(v:ℝ)/(a:ℝ)^2*log d+1)*log ((a:ℝ)*d)+(v:ℝ)/(a:ℝ)^2

theorem bound {a d j : ℕ} (rp : ∀ p∈P, #p=a+1) (rq : ∀ q∈Q, #q=a+2)
    (edge : ∀ p q, 0 < z p q → p.val⊆q.val) (size : Fintype.card α ≤ d)
    (hd : 1 ≤ d) (hj : 1 ≤ j) (H : Finset P) :
    log (#(matchings (leaves z H) (large z H j)):ℝ) ≤ fee #P j d := by
  by_cases pos : 0 < Fintype.card P
  · have f := WindowMatchingBudget.log_count (leaves z H) (large z H j) pos hj hd
      (fun q h => (mem_filter.mp h).2) (fun p => ?_) (fun q _ t _ ne => linear P Q z rp rq edge H q t ne)
    · simpa [fee] using f
    · unfold LinearLeafPivot.deg LinearLeafPivot.hit
      rw [sum_boole]
      apply (FacetSampleCores.upper_degree Q p.val rq (rp _ p.property) _ ?_).trans size
      intro q hq; exact edge p q (mem_filter.mp (mem_filter.mp hq).2).2.2
  · have zero : #P=0 := by simpa using (Nat.eq_zero_of_not_pos pos)
    have lzero (q : Q) : #(leaves z H q)=0 := Nat.eq_zero_of_le_zero
      ((leaves z H q).card_le_univ.trans (by simpa using zero.le))
    have empty : large z H j=∅ := by
      ext q; simp [large,lzero,show ¬j≤0 by omega]
    rw [empty,zero]; simp only [matchings,powerset_empty,filter_singleton]
    have nz : 0 ≤ log ((j:ℝ)*d) := log_nonneg (by exact_mod_cast (show 1≤j*d by nlinarith))
    simp [fee,nz,log_nonneg (by norm_num : (1:ℝ)≤2),add_nonneg (log_nonneg (by norm_num : (1:ℝ)≤2)) nz]

end BooleanLeafMatching
