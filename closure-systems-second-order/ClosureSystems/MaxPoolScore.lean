import ClosureSystems.IntegralPoolScore

/-! Any integral test pool can be pruned to one satisfying the adjacent
degree bound without decreasing its penalized cardinality. The mark sets
are arbitrary and fixed throughout this maximization. -/
open Finset ChangingWitnesses CleanupRequirements PoolEdgePrices SharpPoolDensity
open scoped Classical
namespace MaxPoolScore
variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] in
lemma plain_mono {C S : Family α} (sub : S⊆C) (name : Finset α → α) (marks u : Finset α) :
    plain S name marks u ⊆ plain C name marks u := by
  intro q h
  obtain ⟨a,b⟩ := mem_filter.mp h
  obtain ⟨qS,rel⟩ := mem_filter.mp a
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨sub qS,rel⟩,b⟩

lemma near_mono {C S : Family α} (sub : S⊆C) (name : Finset α → α)
    (marks : Finset α → Finset α) (m L : ℕ) (u : Finset α) :
    nearFee S name marks m L u ≤ nearFee C name marks m L u := by
  unfold nearFee
  apply add_le_add le_rfl
  apply sum_le_sum_of_subset_of_nonneg
  · exact filter_subset_filter _ (plain_mono sub ..)
  · intro _ _ _; unfold unitFee; positivity

lemma adj (C : Family α) (name : Finset α → α) (marks : Finset α → Finset α) (m L : ℕ) (u : Finset α) :
    (#(PoolChain.badUp C (fun p => some (name p)) u):ℝ)/m ≤ nearFee C name marks m L u := by
  let adj := PoolChain.badUp C (fun p => some (name p)) u
  let P := (plain C name (marks u) u).filter (fun q => #(q\u)≤3)
  have geo {q : Finset α} (hq : q ∈ adj) : q ∈ P ∧ #(q\u)=1 := by
    obtain ⟨mem,rank⟩ := mem_filter.mp hq
    obtain ⟨inc,sub,miss⟩ := mem_filter.mp mem
    have size : #(q\u)=1 := by rw [card_sdiff_of_subset sub.le,rank]; omega
    refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨inc,sub,miss _ rfl⟩,?_⟩,by omega⟩,size⟩
    intro h; omega
  have vals : (∑ q ∈ adj, unitFee m L #(q\u))=(#adj:ℝ)/m := by
    rw [sum_congr rfl (fun q h => congrArg (unitFee m L) (geo h).2)]
    simp [unitFee,div_eq_mul_inv]
  change (#adj:ℝ)/m ≤ _ + ∑ q ∈ P, unitFee m L #(q\u)
  rw [← vals]
  apply le_trans (sum_le_sum_of_subset_of_nonneg (fun q h => (geo h).1) (fun q _ _ => by unfold unitFee; positivity))
  exact le_add_of_nonneg_left (by positivity)

noncomputable def score (C : Family α) (name : Finset α → α) (marks : Finset α → Finset α)
    (m L : ℕ) (B : ℝ) := (#C:ℝ)-B*∑ u ∈ C, nearFee C name marks m L u

theorem prune (C : Family α) (name : Finset α → α) (marks : Finset α → Finset α) {m L : ℕ}
    (hm : 0 < m) {B : ℝ} (hB : 32≤B) :
    ∃ S ⊆ C, score C name marks m L B ≤ score S name marks m L B ∧
      ∀ u ∈ S, 32*#(PoolChain.badUp S (fun p => some (name p)) u) ≤ m := by
  let f := fun S => score S name marks m L B
  obtain ⟨S,mem,maxi⟩ := exists_max_image C.powerset f (powerset_nonempty C)
  have sub := mem_powerset.mp mem
  refine ⟨S,sub,maxi C (mem_powerset.mpr Subset.rfl),?_⟩
  intro u hu
  have mx := maxi (S.erase u) (mem_powerset.mpr ((erase_subset ..).trans sub))
  let fee := fun R => nearFee R name marks m L
  have other := sum_le_sum (s := S.erase u) (fun v _ => near_mono (erase_subset u S) name marks m L v)
  change (∑ v ∈ S.erase u, fee (S.erase u) v) ≤ ∑ v ∈ S.erase u, fee S v at other
  have diff := sum_erase_add (f := fee S) S hu
  have card' : (#(S.erase u):ℝ)=(#S:ℝ)-1 := by
    rw [card_erase_of_mem hu,Nat.cast_sub (card_pos.mpr ⟨u,hu⟩),Nat.cast_one]
  change (#(S.erase u):ℝ)-B*(∑ v ∈ S.erase u, fee (S.erase u) v) ≤ (#S:ℝ)-B*(∑ v ∈ S,fee S v) at mx
  rw [card',← diff,mul_add] at mx
  have keep : B*fee S u≤1 := by linarith only [mx,mul_le_mul_of_nonneg_left other (show 0≤B by linarith)]
  have a := adj S name marks m L u
  have val := (mul_le_mul hB a (by positivity) (by linarith : 0≤B)).trans keep
  rw [← mul_div_assoc,div_le_one (by exact_mod_cast hm : (0:ℝ)<(m:ℝ))] at val
  exact_mod_cast val

theorem unrestricted (C : Family α) (name : Finset α → α) (marks : Finset α → Finset α)
    (hout : ∀ u ∈ C, name u ∉ u) {k w L F : ℕ} (even : Fintype.card α=2*k)
    (hm : 1024≤Fintype.card α) (sq : L^2≤Fintype.card α) (hw : 262144≤w)
    (hL : 8*w≤L) (rk : ∀ u ∈ C, k≤#u ∧ #u≤k+L)
    (far : ∀ u ∈ C, #(PoolChain.midExc C (fun u => some (name u)) u)≤F)
    (hf : 256*F≤(Fintype.card α)^2) (tail : F*L^3≤(Fintype.card α)^3) :
    score C name marks (Fintype.card α) L (1000000000000*Real.exp 8) ≤
      ((2*k).choose k:ℝ)*(1+(base w+2*1000000000000)/(Fintype.card α:ℝ)) := by
  obtain ⟨S,sub,bd,near⟩ := prune (L := L) C name marks (show 0<Fintype.card α by omega)
    (B := 1000000000000*Real.exp 8) (by nlinarith [Real.add_one_le_exp (8:ℝ)])
  apply bd.trans
  have sf (u : Finset α) (hu : u ∈ S) : #(PoolChain.midExc S (fun p => some (name p)) u)≤F := by
    apply le_trans (card_le_card (show PoolChain.midExc S _ u ⊆ PoolChain.midExc C (fun p => some (name p)) u from ?_)) (far u (sub hu))
    intro q hq
    obtain ⟨h1,h2⟩ := mem_filter.mp hq
    obtain ⟨h3,h4⟩ := mem_filter.mp h1
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨sub h3,h4⟩,h2⟩
  have density := IntegralPoolScore.bound S name marks (fun u hu => hout u (sub hu)) even hm sq hw hL
    (fun u hu => rk u (sub hu)) near sf hf tail
  unfold score; linarith only [density]

end MaxPoolScore
