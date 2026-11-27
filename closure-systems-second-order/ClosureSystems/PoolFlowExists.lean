import ClosureSystems.PoolFlowGraph

/-! The actual comparison graph has the required rebate. Star bounds apply
to one outside point at one source, and incoming and outgoing mass limits
apply separately even when a site is in both roles. -/
open Finset ChangingWitnesses CleanupRequirements PoolEdgePrices SharpPoolDensity ThresholdRounding PoolFlowGraph
open scoped Classical
namespace PoolFlowExists
variable {α : Type*} [Fintype α] [DecidableEq α]

lemma mark_count (C : Family α) (R : Finset (Vertex C)) (Z : Finset (PoolFlowGraph.Star C)) (name : Finset α → α) :
    (∑ u ∈ sites C R, #(centers name (mark C Z u) u)) ≤ #Z := by
  let fiber := fun u : Finset α => Z.filter (fun p => p.1.val=u)
  have per (u : Finset α) : #(centers name (mark C Z u) u) ≤ #(fiber u) :=
    (card_filter_le ..).trans card_image_le
  have extend : (∑ u ∈ sites C R, #(fiber u)) ≤ ∑ u : Finset α, #(fiber u) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  apply ((sum_le_sum (fun u (_ : u ∈ sites C R) => per u)).trans extend).trans_eq
  exact (card_eq_sum_card_fiberwise (s := Z) (t := (univ : Family α)) (f := fun s : PoolFlowGraph.Star C => s.1.val)
    (fun _ _ => mem_univ _)).symm

theorem integral (C : Family α) (name : Finset α → α) (hout : ∀ u ∈ C, name u ∉ u)
    {k w L F : ℕ} (even : Fintype.card α=2*k) (hm : 1024≤Fintype.card α)
    (sq : L^2≤Fintype.card α) (hw : 262144≤w) (hL : 8*w≤L)
    (rk : ∀ u ∈ C, k≤#u ∧ #u≤k+L)
    (far : ∀ u ∈ C, #(PoolChain.midExc C (fun p => some (name p)) u)≤F)
    (hf : 256*F≤(Fintype.card α)^2) (tail : F*L^3≤(Fintype.card α)^3)
    (R : Finset (Vertex C)) (Z : Finset (PoolFlowGraph.Star C)) :
    (#R:ℝ) - (∑ _s ∈ Z, (3*(1000000000000*Real.exp 8)/(Fintype.card α:ℝ))/3) -
      (∑ e ∈ surviving Prod.fst Prod.snd (stars C) R Z, capacity C name L e) ≤
      ((2*k).choose k:ℝ)*(1+(base w+2*1000000000000)/(Fintype.card α:ℝ)) := by
  let S := sites C R
  let B : ℝ := 1000000000000*Real.exp 8
  let m : ℝ := Fintype.card α
  have sub : S⊆C := by intro u hu; obtain ⟨v,_,rfl⟩ := mem_image.mp hu; exact v.property
  have sf (u : Finset α) (hu : u ∈ S) : #(PoolChain.midExc S (fun p => some (name p)) u)≤F := by
    apply le_trans (card_le_card (show PoolChain.midExc S _ u ⊆ PoolChain.midExc C (fun p => some (name p)) u from ?_)) (far u (sub hu))
    intro q hq
    obtain ⟨h1,h2⟩ := mem_filter.mp hq
    obtain ⟨h3,h4⟩ := mem_filter.mp h1
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨sub h3,h4⟩,h2⟩
  have score := MaxPoolScore.unrestricted S name (mark C Z) (fun u hu => hout u (sub hu)) even hm sq hw hL
    (fun u hu => rk u (sub hu)) sf hf tail
  have cardS : #S=#R := card_image_of_injective _ Subtype.val_injective
  have bound : (∑ u ∈ S, (#(centers name (mark C Z u) u):ℝ)) ≤ (#Z:ℝ) := by
    exact_mod_cast mark_count C R Z name
  have hB : 0≤B/m := by unfold B m; positivity
  have pay := mul_le_mul_of_nonneg_right bound hB
  rw [edge_eq,sum_const,nsmul_eq_mul]
  unfold MaxPoolScore.score nearFee at score
  rw [cardS,sum_add_distrib,← sum_div] at score
  change _ ≤ _ at score
  change (#R:ℝ)-(#Z:ℝ)*(3*B/m/3)-B*(∑ u ∈ S, ∑ q ∈
    (plain S name (mark C Z u) u).filter (fun q => #(q\u)≤3), unitFee (Fintype.card α) L #(q\u)) ≤ _
  apply le_trans _ score
  change _ ≤ (#R:ℝ)-B*((∑ u ∈ S, (#(centers name (mark C Z u) u):ℝ))/m + _)
  ring_nf at pay ⊢
  linarith only [pay]

theorem flow (C : Family α) (name : Finset α → α) (hout : ∀ u ∈ C, name u ∉ u)
    {k w L F : ℕ} (even : Fintype.card α=2*k) (hm : 1024≤Fintype.card α)
    (sq : L^2≤Fintype.card α) (hw : 262144≤w) (hL : 8*w≤L)
    (rk : ∀ u ∈ C, k≤#u ∧ #u≤k+L)
    (far : ∀ u ∈ C, #(PoolChain.midExc C (fun p => some (name p)) u)≤F)
    (hf : 256*F≤(Fintype.card α)^2) (tail : F*L^3≤(Fintype.card α)^3) :
    ∃ f ∈ Set.Icc 0 (capacity C name L),
      (∀ v : Vertex C, (∑ e ∈ univ.filter (fun e : Edge C => e.1=v), f e) ≤ 1) ∧
      (∀ v : Vertex C, (∑ e ∈ univ.filter (fun e : Edge C => e.2=v), f e) ≤ 1) ∧
      (∀ s : PoolFlowGraph.Star C, (∑ e ∈ univ.filter (fun e => s ∈ stars C e), f e) ≤ 3*(1000000000000*Real.exp 8)/(Fintype.card α:ℝ)) ∧
      (#C:ℝ) - (∑ e, f e) ≤ ((2*k).choose k:ℝ)*(1+(base w+2*1000000000000)/(Fintype.card α:ℝ)) := by
  have out := FlowComparison.exists_flow (Prod.fst : Edge C → Vertex C) Prod.snd (stars C)
    (Prod.fst : PoolFlowGraph.Star C → Vertex C) (width C) (owner C) (capacity C name L)
    (fun _ => 3*(1000000000000*Real.exp 8)/(Fintype.card α:ℝ))
    (fun e => by
      unfold capacity
      split
      · unfold unitFee
        positivity
      · exact le_rfl)
    (fun _ => by positivity) _ (integral C name hout even hm sq hw hL rk far hf tail)
  simpa only [Vertex,Fintype.card_coe] using out

end PoolFlowExists
