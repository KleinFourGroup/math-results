import ClosureSystems.FlowOnFilledSites

/-! Actual near and distant incidences from the comparison flow meet
the hypotheses of the filled-pool bound after the two degree cleanups. -/
open Finset Real PoolFlowGraph PoolEdgePrices PoolEntropyRanks FlowOnFilledSites ForcedFibres
open scoped Classical
namespace TerminalFlowCaps
variable {α : Type} [Fintype α] [DecidableEq α]
noncomputable def B : ℕ := ⌈(1000000000000:ℝ)*exp 8⌉₊+1
lemma B_pos : 1 ≤ B := by unfold B; omega
lemma dominates : (1000000000000:ℝ)*exp 8 ≤ B := by
  have h := Nat.le_ceil ((1000000000000:ℝ)*exp 8)
  unfold B; push_cast; linarith
noncomputable def maxFar (n L : ℕ) := (B:ℝ)*L/(n:ℝ)^2
variable (C : Family α) (name : Site α → α) (L : ℕ) (f : Edge C → ℝ)
variable (nn : 0 ≤ f) (hi : f ≤ capacity C name L)
include nn hi

lemma next (p q : C) (h : near C f p.val q.val≠0) : p.val⊆q.val ∧ #q.val=#p.val+1 := by
  by_cases eq : #q.val=#p.val+1
  · rw [near,if_pos eq,value] at h; exact ⟨(live C f name L nn hi p q h).1.le,eq⟩
  · simp [near,eq] at h
lemma nearCap (p q : C) : near C f p.val q.val ≤ (B:ℝ)/Fintype.card α := by
  by_cases h : near C f p.val q.val=0
  · rw [h]; positivity
  obtain ⟨sub,eq⟩ := next C name L f nn hi p q h
  rw [near,if_pos eq,value] at h ⊢
  have active := live C f name L nn hi p q h
  have bound := hi (p,q)
  have size : #(diff C (p,q))=1 := by rw [diff,card_sdiff_of_subset sub]; change #q.val-#p.val=1; omega
  rw [capacity,if_pos active,size,unitFee] at bound
  simp only [Nat.sub_self,pow_zero,pow_one,one_div] at bound
  exact bound.trans (by rw [div_eq_mul_inv]; gcongr; exact dominates)

lemma farCap {n : ℕ} (ground : Fintype.card α=n) (npos : 0<n) (len : L ≤ n) (p : C) (q : Site α) :
    far C f p.val q ≤ maxFar n L := by
  by_cases zero : far C f p.val q=0
  · rw [zero]; unfold maxFar; positivity
  have qc : q∈C := by by_contra h; exact zero (farOutside C f _ _ h)
  let v : C := ⟨q,qc⟩
  obtain ⟨sub,_,lo,up⟩ := farSpec C f name L nn hi p v zero
  change #p.val+2 ≤ #q at lo; change #q ≤ #p.val+3 at up
  have notOne : #q≠#p.val+1 := by omega
  change far C f p.val v.val≠0 at zero
  rw [far,if_neg notOne,value] at zero
  have active := live C f name L nn hi p v zero
  have bound := hi (p,v)
  rw [capacity,if_pos active,ground] at bound
  change far C f p.val v.val ≤ _
  rw [far,if_neg notOne,value]; apply bound.trans
  have sz : #(diff C (p,v))=#q-#p.val := card_sdiff_of_subset sub.le
  have nr : (0:ℝ)<n := by exact_mod_cast npos
  have lr : (L:ℝ) ≤ n := by exact_mod_cast len
  rw [sz]; rcases (by omega : #q-#p.val=2 ∨ #q-#p.val=3) with h|h <;> rw [h] <;> unfold unitFee maxFar
  · norm_num; rw [mul_div_assoc]; gcongr; exact dominates
  · norm_num
    have b := mul_le_mul_of_nonneg_right dominates (show 0 ≤ (L:ℝ)^2 by positivity)
    have l := mul_le_mul_of_nonneg_left lr (show 0 ≤ (B:ℝ)*L by positivity)
    field_simp; nlinarith only [b,l]

lemma headSmall {n F : ℕ} (ground : Fintype.card α=n) (npos : 0<n) (len : L ≤ n)
    (q : C) (deg : #(farHeads C name q.val) ≤ F) :
    inc C (far C f) q.val ≤ (F:ℝ)*maxFar n L := by
  let S := farHeads C name q.val
  have eq : inc C (far C f) q.val=∑ p∈S,far C f p q.val := by
    symm; apply sum_subset (filter_subset _ _); intro p hp out
    by_contra ne
    exact out (mem_filter.mpr ⟨hp,farSpec C f name L nn hi ⟨p,hp⟩ q ne⟩)
  rw [eq]; calc
    _ ≤ ∑ _p∈S,maxFar n L := sum_le_sum (fun p hp => farCap C name L f nn hi ground npos len ⟨p,(mem_filter.mp hp).1⟩ q.val)
    _ = (#S:ℝ)*maxFar n L := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast deg) (by unfold maxFar; positivity)

lemma tailSmall {n F : ℕ} (ground : Fintype.card α=n) (npos : 0<n) (len : L ≤ n)
    (p : C) (deg : #(PoolChain.midExc C (fun p => some (name p)) p.val) ≤ F) :
    out C (far C f) p.val ≤ (F:ℝ)*maxFar n L := by
  let S := PoolChain.midExc C (fun p => some (name p)) p.val
  have eq : out C (far C f) p.val=∑ q∈S,far C f p.val q := by
    symm; apply sum_subset ((filter_subset _ _).trans (filter_subset _ _)); intro q hq out
    by_contra ne
    obtain ⟨sub,miss,lo,_⟩ := farSpec C f name L nn hi p ⟨q,hq⟩ ne
    exact out (mem_filter.mpr ⟨mem_filter.mpr ⟨hq,sub,by simpa using miss⟩,lo⟩)
  rw [eq]; calc
    _ ≤ ∑ _q∈S,maxFar n L := sum_le_sum (fun q _ => farCap C name L f nn hi ground npos len p q)
    _ = (#S:ℝ)*maxFar n L := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast deg) (by unfold maxFar; positivity)

end TerminalFlowCaps
