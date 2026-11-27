import ClosureSystems.WindowFeeAverage

/-! The finite weighted entropy inequality for two actual partial adjacent
Boolean ranks. Every error is explicit and all weights, triggers and
surcharges refer to the same global law. -/
open Finset Real RestrictedWindowOrder WindowCoverWeights WindowHubTransfer WindowSupportBounds
open WindowAveraging CoreFlowMoment WindowHubLeaves SplitEntropy FarStarEntropy AdjacentWindowScale AtWindowGlobal
open scoped Classical
namespace AdjacentRowFinite
variable {α A : Type} [Fintype α] [DecidableEq α] [Fintype A]

lemma average {I : Type} (U : Finset I) (f : I → A → ℝ) (m : A → ℝ) :
    (∑ i ∈ U, ∑ a, m a*f i a)=∑ a, m a*(∑ i ∈ U, f i a) := by
  rw [sum_comm]; simp only [mul_sum]

theorem row (P Q : Finset (Finset α)) (w : P → Q → ℝ) {n k : ℕ} (d : Design n k)
    (v : d.Valid) (rp : ∀ p∈P, #p=k+1) (rq : ∀ q∈Q, #q=k+2) (ground : Fintype.card α≤n)
    (hw : ∀ p q, 0 ≤ w p q) (cap : ∀ p q, w p q≤d.c) (edge : ∀ p q, 0 < w p q → p.val⊆q.val)
    (b : Q → ℝ) (lo : ∀ q, 3/4≤b q) (hi : ∀ q, b q≤1) (inc : ∀ q, incoming w q≤b q)
    (rows : ∀ p, outgoing w p≤1) (sel : A → Finset Q) (is : List Q) (nd : is.Nodup)
    (full : is.toFinset=univ) (m : A → ℝ) (hm : ∀ a, 0 ≤ m a) :
    ordered (fun q a => decide (q∈sel a)) b is m ≤
      (mass m*(∑ q : Q, (b q-incoming w q))+
       (∑ a, m a*((∑ p ∈ hub w (sel a), outgoing w p)+
         (#(light P Q w ∩ hub w (sel a)):ℝ)/8)))*log 2+
      mass m*(WindowFeeAverage.rawError d (Fintype.card α) #P #Q #(light P Q w)/((k+2).choose d.l:ℝ)) := by
  let W := windows α d.l
  let x := fun q a => decide (q∈sel a)
  let sl := slack P Q w b
  let vq := localWeight P Q w sl d.ρ
  let M : ℝ := (k+2).choose d.l
  let N : ℝ := (k+1).choose d.l
  have eb := WindowFeeAverage.total P Q w d v rp rq hw cap edge b
    (fun q => (inc q).trans (hi q)) lo rows
  have each := sum_le_sum (s := W) (fun U wu => applyWindow P Q w d v U wu rp rq ground hw cap edge
    b inc hi sel is nd full m hm)
  obtain ⟨_,rank,_,_,_,_,big,_⟩ := v
  have μ := mass_nonneg hm
  have sr := d.ratio rank
  have rate := d.light_rate big
  have mp : 0 < M := by dsimp [M]; exact_mod_cast Nat.choose_pos (by omega : d.l ≤ k+2)
  have entropy := WindowCoverWeights.entropy P Q w rp rq (fun p q ne => edge p q (lt_of_le_of_ne (hw p q) ne.symm))
    hw sl (fun q => sub_nonneg.mpr (inc q)) d.rescale.le sr x is m hm
  have original : (fun q => sl q+∑ p, w p q)=b := by funext q; simp [sl,slack,incoming]
  rw [original] at entropy
  have slsum : (∑ U ∈ W, ∑ q : RestrictedWindowOrder.row Q U, sl (incl Q U q))=M*(∑ q, sl q) := by
    simp_rw [sumRow Q _ sl]; exact siteSum Q rq _ univ sl
  let lights := fun a => light P Q w ∩ hub w (sel a)
  have leSum : (∑ U ∈ W, ∑ a, m a*(#(restrictSites P U (lights a)):ℝ))=
      N*(∑ a, m a*(#(lights a):ℝ)) := by
    rw [average]; dsimp only [W]; simp_rw [restricted P rp d.l]
    rw [mul_sum]; apply sum_congr rfl; intro a _; dsimp [N]; ring
  have outSum : (∑ U ∈ W, ∑ a, m a*WindowRemainder.income (scaled P Q U w d.ρ)
      (hub (scaled P Q U w d.ρ) (restrictSites Q U (sel a))))=
      M*(∑ a, m a*(∑ p ∈ hub w (sel a), outgoing w p)) := by
    rw [average]; dsimp only [W]; simp_rw [WindowAveraging.income P Q w rp d.l _ d.rescale hw edge,sr]
    rw [mul_sum]; apply sum_congr rfl; intro a _; dsimp [M,outgoing]; ring
  change (∑ U ∈ W, ordered x (vq U) (is.filter (fun q => decide (U⊆q.val))) m) ≤
    ∑ U ∈ W, (mass m*(fee P Q w d U b+(∑ q : RestrictedWindowOrder.row Q U, sl (incl Q U q))*log 2)+
      d.V*d.t*(∑ a, m a*(#(restrictSites P U (lights a)):ℝ))+
      (∑ a, m a*WindowRemainder.income (scaled P Q U w d.ρ) (hub (scaled P Q U w d.ρ) (restrictSites Q U (sel a))))*log 2) at each
  simp only [sum_add_distrib,← mul_sum,← sum_mul] at each
  rw [slsum,leSum,outSum,rate] at each
  have h := entropy.trans each
  let err := WindowFeeAverage.rawError d (Fintype.card α) #P #Q #(light P Q w)
  have paid : mass m*(∑ U ∈ W, fee P Q w d U b) ≤ mass m*err := mul_le_mul_of_nonneg_left eb μ
  have ratioLight : (d.ρ*log 2/8)*N=M*(log 2/8) := by
    change d.ρ*N=M at sr; rw [← sr]; ring
  change M*ordered x b is m ≤ _ at h
  change ordered x b is m ≤ (mass m*(∑ q, sl q)+
    (∑ a, m a*((∑ p∈hub w (sel a),outgoing w p)+(#(lights a):ℝ)/8)))*log 2+mass m*(err/M)
  apply le_of_mul_le_mul_left _ mp
  simp only [mul_add,sum_add_distrib,mul_div_assoc',← sum_div]
  have canc : M*(mass m*err)/M=mass m*err := by field_simp
  rw [canc]
  linarith only [h,paid,congrArg (fun v : ℝ => v*(∑ a, m a*(#(lights a):ℝ))) ratioLight]

end AdjacentRowFinite
