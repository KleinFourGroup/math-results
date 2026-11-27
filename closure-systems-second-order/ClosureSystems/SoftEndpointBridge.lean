import ClosureSystems.BadPivotFuture

/-! # A protected bridge for each endpoint without global long protection

For fixed endpoint w retain just the sources whose named label lies in w.
This temporary pool has exact protection. Every labeled family F_x with
x∈w is unchanged, so its actual random-cut term is unchanged. Its multiple
witness statistic can only decrease. A lost visit is a true label omission.
-/
open Finset ChainModel StoppedDyadCharge AcquiredPointLift ChangingWitnesses
open PivotInstance PivotCut PivotPool
open scoped Classical
namespace SoftEndpointBridge
variable {α : Type*} [Fintype α] [DecidableEq α]

def keep (C : Family α) (name : Finset α → α) (w : Finset α) : Family α :=
  C.filter (fun u => name u ∈ w)

lemma g_mono {A C : Family α} (h : A ⊆ C) (lab : Finset α → Option α) (v : Finset α) :
    g A lab v ≤ g C lab v := by
  have hw : W A lab v ⊆ W C lab v := by
    intro y hy
    obtain ⟨hyv,u,hu,hs,he⟩ := (mem_filter.mp hy).2
    exact mem_filter.mpr ⟨mem_univ _,hyv,u,h hu,hs,he⟩
  have hc := card_le_card hw
  unfold g
  split_ifs <;> norm_cast <;> omega

def missed (C : Family α) (name : Finset α → α) (lo a₀ t : ℕ) (f : Path α) : Prop :=
  ∃ a ∈ Icc lo a₀, f a ∈ C ∧ name (f a) ∉ f t

lemma gap_cover (C : Family α) (name : Finset α → α) (lo a₀ t : ℕ) (w : Finset α) :
    count (fun τ => pre τ t=w ∧ ∃ a ∈ Icc lo a₀, pre τ a ∈ C) ≤
      count (fun τ => pre τ t=w ∧ ∃ a ∈ Icc lo a₀, pre τ a ∈ keep C name w) +
      count (fun τ => pre τ t=w ∧ missed C name lo a₀ t (pre τ)) := by
  let E (D : Family α) (τ : Ordering α) := pre τ t=w ∧ ∃ a ∈ Icc lo a₀, pre τ a ∈ D
  let M (τ : Ordering α) := pre τ t=w ∧ missed C name lo a₀ t (pre τ)
  have sub : univ.filter (E C) ⊆ (univ.filter (E (keep C name w))) ∪ univ.filter M := by
    intro τ ht
    obtain ⟨hw',a,ha,hc⟩ := (mem_filter.mp ht).2
    by_cases hit : name (pre τ a) ∈ w
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hw',a,ha,mem_filter.mpr ⟨hc,hit⟩⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hw',a,ha,hc,by rwa [hw']⟩)
  unfold count; exact_mod_cast (card_le_card sub).trans (card_union_le ..)

theorem pivot (C : Family α) (lab : Finset α → Option α) (name : Finset α → α)
    (hname : ∀ u ∈ C, lab u=some (name u) ∧ name u ∉ u) {lo a₀ b s t R : ℕ}
    {w : Finset α} (hw : #w=t) (hbt : b<t) (hd : 3 ≤ t-b) (hs : 1 ≤ s)
    (hRa : R+a₀ ≤ b) (half : t-lo ≤ 2*(t-b)) (Js : Finset ℕ) (hJs : Js ⊆ Icc s R)
    (hne : Js.Nonempty) {μ ε : ℝ} (hμ : 0<μ) (hε : 0<ε) :
    count (fun τ => pre τ t=w ∧ ∃ a ∈ Icc lo a₀, pre τ a ∈ C) / count (fun τ => pre τ t=w) ≤
      2 * (8*((t-b:ℕ):ℝ)/(t:ℝ) + ε*μ + 16/(ε*μ)*
        ((((t-b-1+s:ℕ):ℝ)/(s:ℝ))*∑ x ∈ w, cutTerm (F C lab x) b t R Js w x +
          HyperPairs.ex (t-b) (fun D : Finset w => g C lab (w \ emb w D)))) +
      count (fun τ => pre τ t=w ∧ missed C name lo a₀ t (pre τ)) / count (fun τ => pre τ t=w) := by
  let S := keep C name w
  have good := pivot_gap S lab hw hbt hd hs hRa half Js hJs hne (by
    intro u hu _ _ _
    obtain ⟨hc,hw'⟩ := mem_filter.mp hu
    exact ⟨name u,(hname u hc).1,hw',(hname u hc).2⟩) hμ hε
  have f_eq (x : α) (hx : x ∈ w) : F S lab x = F C lab x := by
    ext u
    simp only [S,keep,F,mem_filter]
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    · rintro ⟨hu,he⟩
      exact ⟨⟨hu,Option.some.inj ((hname u hu).1.symm.trans he) ▸ hx⟩,he⟩
  rw [sum_congr rfl (fun x hx => congrArg (fun E => cutTerm E b t R Js w x) (f_eq x hx))] at good
  have ex_le : HyperPairs.ex (t-b) (fun D : Finset w => g S lab (w \ emb w D)) ≤
      HyperPairs.ex (t-b) (fun D : Finset w => g C lab (w \ emb w D)) := by
    unfold HyperPairs.ex
    apply div_le_div_of_nonneg_right (sum_le_sum (fun D _ => g_mono (filter_subset ..) lab (w \ emb w D))) (Nat.cast_nonneg _)
  have phase := div_le_div_of_nonneg_right (gap_cover C name lo a₀ t w) (site_positive hw).le
  rw [add_div] at phase
  apply phase.trans
  refine add_le_add ?_ le_rfl
  refine good.trans ?_
  rw [mul_div_assoc 8]
  gcongr

end SoftEndpointBridge
