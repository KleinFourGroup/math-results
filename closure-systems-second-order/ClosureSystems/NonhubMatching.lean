import ClosureSystems.BooleanLeafMatching
/-! Only nonhub vertices are available to the matching of selected
large-leaf columns. This records the conditional size of that carrier. -/
open Finset Real BooleanLeafMatching WindowHubLeaves LeafMatchingCount LinearLeafPivot
open scoped Classical
namespace NonhubMatching
variable {E V : Type*} [DecidableEq E] [DecidableEq V] [Fintype V]

theorem bound (L : E → Finset V) (U : Finset E) (S : Finset V)
    (sub : ∀ e,L e⊆S) {a d : ℕ} (ha : 1≤a) (hd : 1≤d)
    (sizes : ∀ e∈U,a≤#(L e)) (degs : ∀ v,deg L U v≤d)
    (lin : ∀ e∈U,∀ f∈U,e≠f → #(L e∩L f)≤1) :
    log (#(matchings L U):ℝ) ≤ fee #S a d := by
  classical
  let l := fun e => (L e).subtype (·∈S)
  have back (e : E) : (l e).map (Function.Embedding.subtype (·∈S))=L e := by
    rw [subtype_map]; exact filter_true_of_mem (fun v hv => sub e hv)
  have card (e : E) : #(l e)=#(L e) := by rw [←back e,card_map]
  have inter (e f : E) : #(l e∩l f)=#(L e∩L f) := by
    rw [←back e,←back f,←map_inter,card_map]
  have same : matchings l U=matchings L U := by
    ext T; simp only [matchings,mem_filter,mem_powerset]
    have dis (e f : E) : Disjoint (l e) (l f) ↔ Disjoint (L e) (L f) := by
      simp only [disjoint_iff_inter_eq_empty,←card_eq_zero,inter]
    constructor
    · rintro ⟨s,p⟩; exact ⟨s,fun _ a _ b ne => (dis _ _).mp (p a b ne)⟩
    · rintro ⟨s,p⟩; exact ⟨s,fun _ a _ b ne => (dis _ _).mpr (p a b ne)⟩
  by_cases pos : 0<#S
  · rw [←same]
    have main := WindowMatchingBudget.log_count l U (by simpa using pos) ha hd
      (fun e he => (sizes e he).trans_eq (card e).symm) (fun v => ?_)
      (fun e he f hf ne => (inter e f).le.trans (lin e he f hf ne))
    · simpa [fee] using main
    · simpa [deg,hit,l] using degs v.val
  · have z : #S=0 := by omega
    have empty : U=∅ := eq_empty_iff_forall_notMem.mpr (fun e he => by
      have a := sizes e he; have b := card_le_card (sub e); omega)
    rw [empty,z]; simp only [matchings,powerset_empty,filter_singleton]
    have nn := log_nonneg (show (1:ℝ)≤a*d by exact_mod_cast (show 1≤a*d by nlinarith))
    simp [fee,nn,add_nonneg (log_nonneg (by norm_num : (1:ℝ)≤2)) nn]

theorem leaves_bound {α : Type*} [Fintype α] [DecidableEq α] (P Q : Finset (Finset α)) (z : P → Q → ℝ)
    {a d j : ℕ} (rp : ∀ p∈P,#p=a+1) (rq : ∀ q∈Q,#q=a+2)
    (edge : ∀ p q,0<z p q → p.val⊆q.val) (size : Fintype.card α≤d)
    (hd : 1≤d) (hj : 1≤j) (H : Finset P) :
    log (#(matchings (leaves z H) (large z H j)):ℝ) ≤ fee #Hᶜ j d := by
  apply bound _ _ Hᶜ (fun q p hp => mem_compl.mpr (mem_filter.mp hp).2.1) hj hd
    (fun q h => (mem_filter.mp h).2) _ (fun q _ t _ ne => linear P Q z rp rq edge H q t ne)
  intro p; unfold deg hit; rw [sum_boole]
  apply (FacetSampleCores.upper_degree Q p.val rq (rp _ p.property) _ ?_).trans size
  intro q hq; exact edge p q (mem_filter.mp (mem_filter.mp hq).2).2.2

theorem actual {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]
    (z : P → Q → ℝ) (sel : Finset Q) :
    (∑ q∈sel,#(leaves z (hub z sel) q)) ≤ #(hub z sel)ᶜ := by
  rw [←card_biUnion (WindowHubLeaves.disjoint z sel)]; apply card_le_card
  intro p hp; obtain ⟨q,_,h⟩ := mem_biUnion.mp hp; exact mem_compl.mpr (mem_filter.mp h).2.1

end NonhubMatching
