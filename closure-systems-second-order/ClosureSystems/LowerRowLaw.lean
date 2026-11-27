import ClosureSystems.FullLowerGeometry
import ClosureSystems.OrderedFilledLaw
/-! The Gibbs entropy of all real upper subsets with one base choice
per nonhub is exactly log Zlev less the expected number of free sites. -/
open Finset Real FullLowerGeometry WindowHubLeaves G2Product SplitEntropy FarStarEntropy
open scoped Classical
namespace LowerRowLaw
variable {α : Type} [Fintype α] [DecidableEq α]
abbrev Outcomes (α : Type) [Fintype α] [DecidableEq α] (i : ℕ) := ↥(rank α (i+1)).powerset
def selected (i : ℕ) (a : Outcomes α i) : Finset (rank α (i+1)) :=
  univ.filter (fun q => q.val∈a.val)
noncomputable def nonhubs (i : ℕ) (a : Outcomes α i) := #(hub (w i) (selected i a))ᶜ
noncomputable def law (i : ℕ) (a : Outcomes α i) : ℝ := 2^(nonhubs i a)
lemma recover_select (i : ℕ) (a : Outcomes α i) :
    (selected i a).image Subtype.val=a.val := by
  ext q; constructor
  · intro h; obtain ⟨v,hv,rfl⟩ := mem_image.mp h; exact (mem_filter.mp hv).2
  · intro h; let v : rank α (i+1) := ⟨q,mem_powerset.mp a.property h⟩
    exact mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
lemma hubs (i : ℕ) (a : Outcomes α i) (big : i<Fintype.card α) :
    (hub (w i) (selected i a)).image Subtype.val=hubsAt i a.val := by
  have eq (p : rank α i) :
      #((selected i a).filter (fun q => 0<w i p q))=#(a.val.filter (fun q => p.val⊆q)) := by
    rw [←card_image_of_injective _ Subtype.val_injective,←recover_select i a,filter_image]
    simp_rw [positive big]
  ext p; constructor
  · intro h; obtain ⟨s,hs,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨s.property,(mem_filter.mp hs).2.trans_eq (eq s)⟩
  · intro h; obtain ⟨hr,num⟩ := mem_filter.mp h
    let v : rank α i := ⟨p,hr⟩
    exact mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,num.trans_eq (eq v).symm⟩,rfl⟩

lemma value (i : ℕ) (big : i<Fintype.card α) :
    mass (law (α:=α) i)=(Zlev α i:ℝ) := by
  have num (a : Outcomes α i) : nonhubs i a=(Fintype.card α).choose i-#(hubsAt i a.val) := by
    rw [nonhubs,card_compl,←hubs i a big,card_image_of_injective _ Subtype.val_injective,Fintype.card_coe]
    simp [rank]
  unfold mass law Zlev; simp_rw [num]; push_cast
  exact sum_coe_sort (rank α (i+1)).powerset (fun a => (2:ℝ)^((Fintype.card α).choose i-#(hubsAt i a)))

theorem info (i : ℕ) (big : i<Fintype.card α) (is : List (rank α (i+1)))
    (full : is.toFinset=univ) :
    ordered (fun q a => decide (q∈selected (α:=α) i a)) (fun _ => 1) is (law i) =
      mass (law (α:=α) i)*log (Zlev α i)-
      (∑ a,law (α:=α) i a*(nonhubs i a:ℝ))*log 2 := by
  have obs := OrderedFilledLaw.recover (fun q a => decide (q∈selected (α:=α) i a)) is (law i) (by
    intro a b _ _ eq; apply Subtype.ext
    rw [←recover_select i a,←recover_select i b]; congr 1; ext q
    have hh : q∈is := List.mem_toFinset.mp (full ▸ mem_univ q)
    simpa only [decide_eq_decide] using eq q hh)
  rw [obs,potential]; unfold xlog
  conv_lhs => arg 1; arg 2; rw [value i big]
  rw [sum_mul]; congr 1
  apply sum_congr rfl; intro a _
  have eq : log (law i a)=(nonhubs i a:ℝ)*log 2 := by rw [law,log_pow]
  rw [eq]; ring

end LowerRowLaw
