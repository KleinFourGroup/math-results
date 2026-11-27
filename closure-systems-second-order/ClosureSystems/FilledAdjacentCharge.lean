import ClosureSystems.PoolEntropyRanks
import ClosureSystems.PoolOrderRestriction

/-! One full adjacent rank of the actual filled observation. Every local
hub fee is charged to the corresponding site forced in its recovered
generator, with all ranks sharing the same original order. -/
open Finset SplitEntropy FarStarEntropy CoreFlowMoment WindowHubLeaves ForcedFibres BlockIndependent
open WindowSupportBounds PoolEntropyRanks Real PolynomialWindowScales
open scoped Classical
namespace FilledAdjacentCharge
variable {α : Type} [Fintype α] [DecidableEq α]
noncomputable def perSite (B n : ℕ) := 20*(1+(B:ℝ))*SharpAdjacentRows.constant B/n
noncomputable def perRow (B n : ℕ) := 27*(1+(B:ℝ))*SharpAdjacentRows.constant B*(n.choose (n/2):ℝ)/((n:ℝ)*sqrt n)

lemma hubPrice (P Q : Family α) (w : P → Q → ℝ) (T C : Family α) (sub : T⊆C) (hw : ∀ p q,0≤w p q)
    (incid : ∀ p q,0<w p q → p.val⊆q.val ∧ #q.val=#p.val+1) :
    (∑ p∈hub w (selected Q T),outgoing w p)+(#(light P Q w ∩ hub w (selected Q T)):ℝ)/8 ≤
      ∑ p : P, if ForcedAt (irr T) p.val then nearFee (outgoing w p) else 0 := by
  let H := hub w (selected Q T); let D := light P Q w
  have atoms (p : P) : nearFee (outgoing w p)=outgoing w p+(if p∈D then (1:ℝ)/8 else 0) := by
    simp [nearFee,D,light]
  have total : (∑ p∈H, if p∈D then (1:ℝ)/8 else 0)=(#(D∩H):ℝ)/8 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_comm,sum_const,nsmul_eq_mul]; ring
  have eq : (∑ p∈H, nearFee (outgoing w p))=(∑ p∈H,outgoing w p)+(#(D∩H):ℝ)/8 := by simp_rw [atoms]; rw [sum_add_distrib,total]
  change _≤_; rw [← eq]
  calc
    _ = ∑ p∈H, if ForcedAt (irr T) p.val then nearFee (outgoing w p) else 0 := by
      apply sum_congr rfl; intro p hp; rw [if_pos (hub_forced P Q w T C sub incid p hp)]
    _ ≤ _ := by apply sum_le_sum_of_subset_of_nonneg (subset_univ _) ; intro p _ _; split
                · rw [atoms]; apply add_nonneg (sum_nonneg (fun q _ => hw p q)); split <;> norm_num
                · exact le_rfl

theorem row (C : Family α) (f : Site α → Site α → ℝ) (b : Site α → ℝ) {n k B : ℕ}
    (ground : Fintype.card α=n) (b1 : 1≤B) (large : (threshold B)^100≤n)
    (low : n≤3*(k+1)) (high : n≤3*(n-(k+2))) (rn : k+2≤n)
    (hw : ∀ p∈C,∀ q∈C,0≤f p q) (cap : ∀ p∈C,∀ q∈C,f p q≤(B:ℝ)/n)
    (next : ∀ p∈C,∀ q∈C,f p q≠0 → p⊆q ∧ #q=#p+1)
    (bl : ∀ q∈C,3/4≤b q) (bh : ∀ q∈C,b q≤1) (ih : ∀ q∈C,inc C f q≤b q)
    (oh : ∀ p∈C,out C f p≤1) (is : List (Site α)) (nd : is.Nodup) (full : is.toFinset=C)
    (m : Family α → ℝ) (hm : ∀ T,0 ≤ m T) (supp : ∀ T,m T≠0 → T⊆C) :
    ordered (fun q (T : Family α) => decide (q∈T)) b (is.filter (fun q => decide (q∈level C (k+2)))) m ≤
      (mass m*(∑ q∈level C (k+2), (b q-inc C f q)) +
       ∑ T,m T*(∑ p∈level C (k+1),if ForcedAt (irr T) p then nearFee (out C f p) else 0))*log 2+
      mass m*(perSite B n*((#(level C (k+1)):ℝ)+#(level C (k+2)))+perRow B n) := by
  let P := level C (k+1); let Q := level C (k+2)
  let w := fun (p : P) (q : Q) => f p.val q.val
  have ranks := fun p hp q hq ne => (next p hp q hq ne).2
  have oi (p : P) : outgoing w p=out C f p.val := outflow C f (k+1) ranks p
  have ii (q : Q) : incoming w q=inc C f q.val := income C f (k+1) ranks q
  have pos (p : P) (q : Q) := hw p.val (level_mem _ _ p) q.val (level_mem _ _ q)
  have edges (p : P) (q : Q) (wp : 0<w p q) := next _ (level_mem _ _ p) _ (level_mem _ _ q) wp.ne'
  have allq : Q⊆is.toFinset := full.symm ▸ filter_subset _ _
  have loc := SharpAdjacentRows.row P Q w ground b1 large low high rn
    (fun _ h => (mem_filter.mp h).2) (fun _ h => (mem_filter.mp h).2) pos
    (fun p q => cap _ (level_mem _ _ p) _ (level_mem _ _ q)) (fun p q wp => (edges p q wp).1)
    (fun q => b q.val) (fun q => bl _ (level_mem _ _ q)) (fun q => bh _ (level_mem _ _ q))
    (fun q => (ii q) ▸ ih _ (level_mem _ _ q)) (fun p => (oi p) ▸ oh _ (level_mem _ _ p))
    (selected Q) (PoolOrderRestriction.collect Q is) (PoolOrderRestriction.nodup Q is nd)
    (PoolOrderRestriction.full Q is allq) m hm
  have bits : (fun (q : Q) T => decide (q∈selected Q T))=(fun q T => decide (q.val∈T)) := by funext q T; simp [selected]
  rw [bits,← PoolOrderRestriction.ordered_eq Q (fun q T => decide (q∈T)) b is m] at loc
  have incSum : (∑ q : Q,(b q.val-incoming w q))=∑ q∈Q,(b q-inc C f q) := by simp_rw [ii]; exact sum_coe_sort Q (fun q => b q-inc C f q)
  have expected := sum_le_sum (s:=univ) (fun (T : Family α) _ => show m T*((∑ p∈hub w (selected Q T),outgoing w p)+
      (#(light P Q w ∩ hub w (selected Q T)):ℝ)/8)≤ m T*(∑ p∈P,if ForcedAt (irr T) p then nearFee (out C f p) else 0) by
    by_cases zero : m T=0
    · simp [zero]
    apply mul_le_mul_of_nonneg_left _ (hm T)
    have h := hubPrice P Q w T C (supp T zero) pos edges
    simp_rw [oi] at h
    simp_rw [oi]
    exact h.trans_eq (sum_coe_sort P (fun p => if ForcedAt (irr T) p then nearFee (out C f p) else 0)))
  rw [incSum] at loc
  change ordered (fun q (T : Family α) => decide (q∈T)) b (is.filter (fun q => decide (q∈Q))) m ≤ (mass m*(∑ q∈Q,(b q-inc C f q))+∑ T,m T*(∑ p∈P,if ForcedAt (irr T) p then nearFee (out C f p) else 0))*log 2+
    mass m*(perSite B n*((#P:ℝ)+#Q)+perRow B n)
  apply loc.trans
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right (add_le_add le_rfl expected) (log_nonneg (by norm_num))
  · apply le_of_eq; unfold perSite perRow; ring
end FilledAdjacentCharge
