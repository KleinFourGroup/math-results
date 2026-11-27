import ClosureSystems.PoolFlowExists
import ClosureSystems.PoolEntropyRanks

/-! Extend a flow on the actual vertex subtype by zero to the original
Boolean sites, preserving heads, tails and star sums exactly. -/
open Finset Real PoolFlowGraph PoolEntropyRanks ForcedFibres
open scoped Classical
namespace FlowOnFilledSites
variable {α : Type} [Fintype α] [DecidableEq α]
variable (C : Family α) (f : Edge C → ℝ)
noncomputable def whole (p q : Site α) := if hp:p∈C then if hq:q∈C then f (⟨p,hp⟩,⟨q,hq⟩) else 0 else 0
noncomputable def near (p q : Site α) := if #q=#p+1 then whole C f p q else 0
noncomputable def far (p q : Site α) := if #q=#p+1 then 0 else whole C f p q
lemma parts (p q : Site α) : near C f p q+far C f p q=whole C f p q := by
  by_cases h : #q=#p+1 <;> simp [near,far,h]
lemma value (p q : C) : whole C f p.val q.val=f (p,q) := by simp [whole,p.property,q.property]
lemma nonneg (nn : 0 ≤ f) (p q : Site α) : 0 ≤ whole C f p q := by
  dsimp [whole]; split <;> first | exact le_rfl | split <;> first | exact le_rfl | apply nn
lemma piecesNonneg (nn : 0 ≤ f) (p q : Site α) : 0 ≤ near C f p q ∧ 0 ≤ far C f p q := by
  by_cases eq : #q=#p+1 <;> simp [near,far,eq,nonneg C f nn]
lemma live (name : Site α → α) (L : ℕ) (nn : 0 ≤ f) (bounds : f ≤ capacity C name L) (p q : C)
    (ne : f (p,q)≠0) : active C name (p,q) := by
  by_contra no
  have hi := bounds (p,q)
  rw [capacity,if_neg no] at hi
  exact ne (le_antisymm hi (nn _))
lemma farOutside (p q : Site α) (hq : q∉C) : far C f p q=0 := by by_cases hp : p∈C <;> simp [far,whole,hq,hp]

lemma row_sum (p : C) : (∑ q∈C,whole C f p.val q)=∑ q : C,f (p,q) := by
  rw [← sum_coe_sort C (whole C f p.val)]; simp_rw [value]
lemma col_sum (q : C) : (∑ p∈C,whole C f p q.val)=∑ p : C,f (p,q) := by
  rw [← sum_coe_sort C (fun p => whole C f p q.val)]; simp_rw [value]
lemma total : (∑ p∈C,∑ q∈C,(near C f p q+far C f p q))=∑ e,f e := by
  simp_rw [parts]
  rw [← sum_coe_sort C (fun p => ∑ q∈C,whole C f p q),Fintype.sum_prod_type]
  apply sum_congr rfl; intro p _; exact row_sum C f p
lemma tailCap (lim : ∀ v : Vertex C,(∑ e∈univ.filter (fun e : Edge C => e.1=v),f e) ≤ 1) (p : C) :
    out C (near C f) p.val+out C (far C f) p.val ≤ 1 := by
  unfold out; rw [← sum_add_distrib]; simp_rw [parts]; rw [row_sum]
  have h := lim p
  simpa [sum_filter,Fintype.sum_prod_type,apply_ite (fun g : C → ℝ => ∑ q,g q)] using h
lemma headCap (lim : ∀ v : Vertex C,(∑ e∈univ.filter (fun e : Edge C => e.2=v),f e) ≤ 1) (q : C) :
    inc C (near C f) q.val+inc C (far C f) q.val ≤ 1 := by
  unfold inc; rw [← sum_add_distrib]; simp_rw [parts]; rw [col_sum]
  simpa [sum_filter,Fintype.sum_prod_type] using lim q

noncomputable def farHeads (name : Site α → α) (q : Site α) :=
  C.filter (fun p => p⊂q ∧ name p∉q ∧ #p+2 ≤ #q ∧ #q ≤ #p+3)
lemma farSpec (name : Site α → α) (L : ℕ) (nn : 0 ≤ f) (bound : f ≤ capacity C name L)
    (p q : C) (ne : far C f p.val q.val≠0) :
    p.val⊂q.val ∧ name p.val∉q.val ∧ #p.val+2 ≤ #q.val ∧ #q.val ≤ #p.val+3 := by
  have notOne : #q.val≠#p.val+1 := by intro h; simp [far,h] at ne
  rw [far,if_neg notOne,value] at ne
  obtain ⟨sub,miss,short⟩ := live C f name L nn bound p q ne
  have lt := card_lt_card sub
  change #(q.val\p.val) ≤ 3 at short
  rw [card_sdiff_of_subset sub.le] at short
  change #p.val < #q.val at lt
  change #q.val-#p.val ≤ 3 at short
  exact ⟨sub,miss,by omega,by omega⟩

lemma starCap (name : Site α → α) (L : ℕ) (nn : 0 ≤ f) (bound : f ≤ capacity C name L)
    {v : ℝ} (lim : ∀ s : PoolFlowGraph.Star C,(∑ e∈univ.filter (fun e => s∈stars C e),f e) ≤ v)
    (p : C) (y : α) (outside : y∉p.val) :
    (∑ q∈C,if y∈q then far C f p.val q else 0) ≤ v := by
  have h := lim (p,y)
  rw [sum_filter,Fintype.sum_prod_type] at h
  rw [← sum_coe_sort C (fun q => if y∈q then far C f p.val q else 0)]
  apply le_trans _ h
  apply le_trans _ (single_le_sum (f:=fun a : C => ∑ q : C, if (p,y)∈stars C (a,q) then f (a,q) else 0)
    (fun a _ => sum_nonneg (fun q _ => by split <;> first | apply nn | exact le_rfl)) (mem_univ p))
  apply sum_le_sum; intro q _
  by_cases m : y∈q.val
  · rw [if_pos m]
    by_cases z : far C f p.val q.val=0
    · rw [z]; split <;> first | apply nn | exact le_rfl
    obtain ⟨sub,_,lo,hi⟩ := farSpec C f name L nn bound p q z
    have sz : #(diff C (p,q))=#q.val-#p.val := card_sdiff_of_subset sub.le
    have key : (p,y)∈stars C (p,q) := by
      rw [stars,if_pos (show 2 ≤ #(diff C (p,q)) ∧ #(diff C (p,q)) ≤ 3 by omega)]
      exact mem_image.mpr ⟨y,mem_sdiff.mpr ⟨m,outside⟩,rfl⟩
    rw [if_pos key,far,if_neg (show #q.val≠#p.val+1 by omega),value]
  · rw [if_neg m]; split <;> first | apply nn | exact le_rfl

end FlowOnFilledSites
