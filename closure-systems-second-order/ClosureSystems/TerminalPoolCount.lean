import ClosureSystems.TerminalFlowCaps
import ClosureSystems.TerminalEntropyError
import ClosureSystems.TerminalWindowArithmetic

/-! Sharp count for every actual terminal pool with two degree lists.
No entropy, density, duality or existence-of-flow hypothesis is required. -/
open Finset Real ForcedFibres BlockIndependent PoolEntropyRanks PoolFlowGraph FlowOnFilledSites
open TerminalFlowCaps TerminalWindowArithmetic PolynomialWindowScales FilledAdjacentCharge
open scoped Classical
namespace TerminalPoolCount
variable {α : Type} [Fintype α] [DecidableEq α]

noncomputable def constant : ℝ :=
  SharpPoolDensity.base 262144+2*1000000000000+TerminalEntropyError.factor B

theorem count (C : Family α) (name : Finset α → α) (outside : ∀ u∈C,name u∉u)
    (G : Finset (Family α)) (ne : G.Nonempty) (ok : ∀ A∈G,IntInd A ∧ A⊆C)
    {n k L : ℕ} (ground : Fintype.card α=n) (even : n=2*k) (big : 1024 ≤ n)
    (large : (threshold B)^100 ≤ n) (sq : L^2 ≤ n) (long : 8*262144 ≤ L)
    (rk : ∀ u∈C,k ≤ #u ∧ #u ≤ k+L) (size : (#C:ℝ) ≤ 4*((n.choose k:ℕ):ℝ))
    (farOut : ∀ u∈C,#(PoolChain.midExc C (fun p => some (name p)) u) ≤ degree n)
    (farIn : ∀ q∈C,#(farHeads C name q) ≤ degree n) :
    logb 2 (#G:ℝ) ≤ (n.choose k:ℝ)*(1+constant/n) := by
  let F := degree n
  let K : ℝ := n.choose k
  let R := rows k L
  have np : 0<n := by omega
  have nr : (0:ℝ)<n := by exact_mod_cast np
  have len : L ≤ n := by nlinarith
  obtain ⟨hf,ft,small,ln,slen⟩ := TerminalWindowArithmetic.scale (F:=F) large sq le_rfl
  obtain ⟨band,cover,rc⟩ := TerminalWindowArithmetic.band even big sq
  have ranks (q : Site α) (mem : q∈C) := cover _ (rk q mem).1 (rk q mem).2
  obtain ⟨f,range,tail,head,star,cost⟩ := PoolFlowExists.flow (F:=F) C name outside (ground.trans even)
    (by simpa only [ground] using big) (by simpa only [ground] using sq) (w:=262144) le_rfl long rk farOut
    (by simpa only [ground] using hf) (by simpa only [ground] using ft)
  have nn : 0 ≤ f := range.1; have hi : f ≤ capacity C name L := range.2
  have limit : (F:ℝ)*maxFar n L ≤ 1/4 := by
    unfold maxFar; rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    have re : 4*(B:ℝ)*(F:ℝ)*(L:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast small
    linarith only [re]
  have distant (p : C) (q : C) (ne : far C f p.val q.val≠0) := (farSpec C f name L nn hi p q ne).1
  have hstar (p : C) (y : α) (hy : y∉p.val) :
      (∑ q∈C,if y∈q then far C f p.val q else 0) ≤ 3*(B:ℝ)/n := by
    have h := starCap C f name L nn hi star p y hy
    rw [ground] at h; apply h.trans; gcongr; exact dominates
  have reb : (#C:ℝ)-(∑ e,f e) ≤ K*(1+(SharpPoolDensity.base 262144+2*1000000000000)/n) := by
    rw [ground,← even] at cost; exact cost
  have loc := SharpFilledPool.count C R (near C f) (far C f) G ne ok ground B_pos large band ranks
    (fun p hp => ⟨name p,outside p hp⟩) (fun p _ q _ => (piecesNonneg C f nn p q).1)
    (fun p hp q hq => ground ▸ nearCap C name L f nn hi ⟨p,hp⟩ ⟨q,hq⟩)
    (fun p hp q hq => TerminalFlowCaps.next C name L f nn hi ⟨p,hp⟩ ⟨q,hq⟩)
    (c:=maxFar n L) (v:=3*(B:ℝ)/n) (by unfold maxFar; positivity) (by positivity)
    (fun p _ q => (piecesNonneg C f nn p q).2)
    (fun p hp q => farCap C name L f nn hi ground np len ⟨p,hp⟩ q)
    (fun p hp q hq => distant ⟨p,hp⟩ ⟨q,hq⟩)
    (fun p hp => hstar ⟨p,hp⟩)
    (fun q hq => headCap C f head ⟨q,hq⟩)
    (fun q hq => (headSmall C name L f nn hi ground np len ⟨q,hq⟩ (farIn q hq)).trans limit)
    (fun p hp => tailCap C f tail ⟨p,hp⟩)
    (fun p hp => ((tailSmall C name L f nn hi ground np len ⟨p,hp⟩ (farOut p hp)).trans limit).trans (by norm_num))
  have countRows : (#R:ℝ) ≤ 2*sqrt n := by dsimp only [R]; rw [rc]; push_cast; exact slen
  have middle : (n.choose (n/2):ℝ)=K := by dsimp [K]; rw [show n/2=k by omega]
  have err := TerminalEntropyError.bound (B:=B) np (show 0 ≤ K by positivity) size countRows middle ln
  rw [total] at loc; unfold maxFar at loc
  change logb 2 (#G:ℝ) ≤ K*(1+constant/n)
  unfold constant; simp only [div_eq_mul_inv] at loc err reb ⊢
  linarith only [loc,err,reb]

end TerminalPoolCount
