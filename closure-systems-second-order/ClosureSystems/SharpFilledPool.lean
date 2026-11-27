import ClosureSystems.AllAdjacentCharge
import ClosureSystems.FilledDistantCharge
import ClosureSystems.SingleForcedBudget

/-! Count the actual intersection-independent families in a surviving
Boolean pool by its size less its paid flow, with square-root summable
errors. All three trigger types spend the same filled forced-site bit. -/
open Finset Real BlockIndependent ForcedFibres OrderedFilledLaw PoolEntropyRanks
open SplitEntropy FarStarEntropy PolynomialWindowScales FilledAdjacentCharge
open scoped Classical
namespace SharpFilledPool
variable {α : Type} [Fintype α] [DecidableEq α]

theorem count (C : Family α) (R : Finset ℕ) (a f : Site α → Site α → ℝ)
    (G : Finset (Family α)) (ne : G.Nonempty) (ok : ∀ A∈G,IntInd A ∧ A⊆C)
    {n B : ℕ} (ground : Fintype.card α=n) (b1 : 1 ≤ B) (large : (threshold B)^100 ≤ n)
    (band : ∀ k∈R,n ≤ 3*(k+1) ∧ n ≤ 3*(n-(k+2)) ∧ k+2 ≤ n)
    (ranks : ∀ q∈C,#q∈R.image (fun k => k+2))
    (outside : ∀ p∈C,∃ y,y∉p)
    (aw : ∀ p∈C,∀ q∈C,0 ≤ a p q) (ac : ∀ p∈C,∀ q∈C,a p q ≤ (B:ℝ)/n)
    (next : ∀ p∈C,∀ q∈C,a p q≠0 → p⊆q ∧ #q=#p+1)
    {c v : ℝ} (cp : 0 ≤ c) (vp : 0 ≤ v)
    (fw : ∀ p∈C,∀ q,0 ≤ f p q) (fc : ∀ p∈C,∀ q,f p q ≤ c)
    (above : ∀ p∈C,∀ q∈C,f p q≠0 → p⊂q)
    (star : ∀ p∈C,∀ y∉p,(∑ q∈C,if y∈q then f p q else 0) ≤ v)
    (head : ∀ q∈C,inc C a q+inc C f q ≤ 1) (fh : ∀ q∈C,inc C f q ≤ 1/4)
    (tail : ∀ p∈C,out C a p+out C f p ≤ 1) (ft : ∀ p∈C,out C f p ≤ 3/8) :
    logb 2 (#G:ℝ) ≤ (#C:ℝ)-(∑ p∈C,∑ q∈C,(a p q+f p q))+
      (#C:ℝ)*(c*logb 2 (n+1)+v)+(perSite B n*(2*#C)+(#R:ℝ)*perRow B n)/log 2 := by
  let m := law C G
  let is := C.toList
  let x := fun q (T : Family α) => decide (q∈T)
  let b := fun q => 1-inc C f q
  have hm := nonneg C G
  have sup := support C G
  have μ := mass_one C G ne ok
  change mass m=1 at μ
  have nd : is.Nodup := C.nodup_toList
  have full : is.toFinset=C := C.toList_toFinset
  have hi (q : Site α) (hq : q∈C) : b q ≤ 1 := by
    have nz : 0 ≤ inc C f q := sum_nonneg (fun p hp => fw p hp q)
    dsimp [b]; linarith
  have oh (p : Site α) (hp : p∈C) : out C a p ≤ 1 := by
    have nz : 0 ≤ out C f p := sum_nonneg (fun q _ => fw p hp q)
    linarith only [nz,tail p hp]
  have adj := AllAdjacentCharge.all_rows C R a b ground b1 large band ranks aw ac next
    (fun q hq => by dsimp [b]; linarith only [fh q hq]) hi
    (fun q hq => by dsimp [b]; linarith only [head q hq]) oh is nd full m hm sup
  have far := FilledDistantCharge.all_sources C f is nd full m hm sup outside above cp vp fw fc star
  have total := exact_order C G ne ok is full
  have spl := SingleForcedBudget.split C f is m
  have absorb := SingleForcedBudget.forced C (out C a) (out C f) tail ft m hm
  let en := fun u => ordered x u is m
  let addCharge := ∑ T,m T*(∑ p∈C,if ForcedAt (irr T) p then nearFee (out C a p) else 0)
  let farCharge := ∑ T,m T*(∑ p∈C,if ForcedAt (irr T) p then out C f p else 0)
  let E := ∑ T,m T*(#(forcedSites C (irr T)):ℝ)
  let slack := (#C:ℝ)-(∑ p∈C,∑ q∈C,(a p q+f p q))
  let err := perSite B n*(2*#C)+(#R:ℝ)*perRow B n
  let name := (#C:ℝ)*(c*logb 2 ((n:ℝ)+1)+v)
  have budget : addCharge+farCharge ≤ E := absorb
  have l2 := Real.log_pos (show (1:ℝ)<2 by norm_num)
  rw [μ,one_mul,one_mul] at adj
  rw [μ,one_mul,ground] at far
  change en b ≤ ((∑ q∈C,(1-inc C f q-inc C a q))+addCharge)*log 2+err at adj
  rw [SingleForcedBudget.slack] at adj
  change en b ≤ (slack+addCharge)*log 2+err at adj
  change (∑ p∈C,en (f p))/log 2 ≤ name+farCharge at far
  change en (fun _ => 1)/log 2=logb 2 (#G:ℝ)+E at total
  change en (fun _ => 1)=en b+∑ p∈C,en (f p) at spl
  rw [spl,add_div] at total
  have adj' : en b/log 2 ≤ slack+addCharge+err/log 2 := by
    apply (div_le_iff₀ l2).mpr
    rwa [add_mul,div_mul_cancel₀ _ l2.ne']
  change logb 2 (#G:ℝ) ≤ slack+name+err/log 2
  linarith only [total,adj',far,budget]

end SharpFilledPool
