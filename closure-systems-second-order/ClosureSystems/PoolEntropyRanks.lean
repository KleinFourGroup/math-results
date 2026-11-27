import ClosureSystems.SharpAdjacentRows
import ClosureSystems.ForcedFibres

/-! Rank restriction of a single original pool and its inclusion weights.
Two different heads one rank above the same facet force it in the
irreducible family recovered from the entire filled observation. -/
open Finset Real FarStarEntropy ForcedFibres BlockIndependent WindowHubLeaves CoreFlowMoment
open scoped Classical
namespace PoolEntropyRanks
variable {α : Type} [Fintype α] [DecidableEq α]
abbrev Site (α : Type) := Finset α
def level (C : Family α) (r : ℕ) := C.filter (fun q => #q=r)
def out (C : Family α) (w : Site α → Site α → ℝ) (p : Site α) := ∑ q∈C,w p q
def inc (C : Family α) (w : Site α → Site α → ℝ) (q : Site α) := ∑ p∈C,w p q
noncomputable def nearFee (v : ℝ) := v+if 0<v ∧ v ≤ 1/2 then 1/8 else 0
def selected (Q : Family α) (T : Family α) := univ.filter (fun q : Q => q.val∈T)

lemma level_eq (C : Family α) (r : ℕ) (q : level C r) : #q.val=r := (mem_filter.mp q.property).2
lemma level_mem (C : Family α) (r : ℕ) (q : level C r) : q.val∈C := (mem_filter.mp q.property).1

lemma income (C : Family α) (w : Site α → Site α → ℝ) (r : ℕ)
    (next : ∀ p∈C, ∀ q∈C, w p q≠0 → #q=#p+1) (q : level C (r+1)) :
    incoming (fun (p : level C r) (v : level C (r+1)) => w p.val v.val) q=inc C w q.val := by
  unfold incoming inc
  rw [sum_coe_sort (level C r) (fun p => w p q.val)]
  exact sum_subset (filter_subset _ _) (fun p hp h => by
    by_contra ne; have hh := next p hp _ (level_mem _ _ q) ne
    exact h (mem_filter.mpr ⟨hp,by have := level_eq _ _ q; omega⟩))

lemma outflow (C : Family α) (w : Site α → Site α → ℝ) (r : ℕ)
    (next : ∀ p∈C, ∀ q∈C, w p q≠0 → #q=#p+1) (p : level C r) :
    outgoing (fun (v : level C r) (q : level C (r+1)) => w v.val q.val) p=out C w p.val := by
  unfold outgoing out
  rw [sum_coe_sort]
  exact sum_subset (filter_subset _ _) (fun q hq h => by
    by_contra ne; exact h (mem_filter.mpr ⟨hq,(next _ (level_mem _ _ p) q hq ne).trans (by rw [level_eq])⟩))

lemma pair_forces {p q t : Site α} {T C : Family α} (sub : T⊆C)
    (one : #q=#p+1) (two : #t=#p+1) (pq : p⊆q) (pt : p⊆t) (qt : q≠t) (hq : q∈T) (ht : t∈T) :
    ForcedAt (irr T) p := by
  have eq : q∩t=p := by
    symm; apply eq_of_subset_of_card_le (show p⊆q∩t from subset_inter pq pt)
    have proper : q∩t ⊂ q := by
      apply Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left,?_⟩
      intro e; have hqt : q⊆t := e ▸ inter_subset_right
      exact qt (eq_of_subset_of_card_le hqt (by omega))
    have := card_lt_card proper; omega
  have flags (v : Site α) (mem : v∈T) (pv : p⊆v) (sz : #v=#p+1) : v∈above T p := by
    exact mem_filter.mpr ⟨mem,Finset.ssubset_iff_subset_ne.mpr ⟨pv,fun h => by rw [h] at sz; omega⟩⟩
  have a := flags q hq pq one; have b := flags t ht pt two
  apply (forced_fill_iff (irr_subset T) (subset_generators_union_forced sub) p).mp
  have small : (above T p).inf id ⊆ q∩t := subset_inter (inf_subset_of_mem a) (inf_subset_of_mem b)
  rw [eq] at small
  exact ⟨⟨q,a⟩,Subset.antisymm small (subset_inf_of_forall (fun v hv => (mem_filter.mp hv).2.1))⟩

lemma hub_forced (P Q : Family α) (w : P → Q → ℝ) (T C : Family α) (sub : T⊆C)
    (incid : ∀ p q, 0<w p q → p.val⊆q.val ∧ #q.val=#p.val+1)
    (p : P) (h : p∈hub w (selected Q T)) : ForcedAt (irr T) p.val := by
  obtain ⟨q,hq,t,ht,ne⟩ := one_lt_card.mp (mem_filter.mp h).2
  obtain ⟨sq,pq⟩ := mem_filter.mp hq; obtain ⟨st,pt⟩ := mem_filter.mp ht
  exact pair_forces sub (incid p q pq).2 (incid p t pt).2 (incid p q pq).1 (incid p t pt).1
    (fun e => ne (Subtype.ext e)) (mem_filter.mp sq).2 (mem_filter.mp st).2

end PoolEntropyRanks
