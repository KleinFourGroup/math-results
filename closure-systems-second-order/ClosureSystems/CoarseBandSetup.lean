import ClosureSystems.CoarseLowerPass
import ClosureSystems.CoarseUpperPass
import ClosureSystems.CoarsePoolSize
import ClosureSystems.TerminalPoolCount
/-! Actual lower and upper query passes followed by the terminal
entropy theorem. The displayed extra exponent contains only the
three query budgets, in natural-log units. -/
open Finset Real CoarseFamilies ForcedFibres BlockIndependent
open TerminalFlowCaps TerminalWindowArithmetic PolynomialWindowScales
open scoped Classical
namespace CoarseBandSetup
set_option maxRecDepth 4500
variable {α : Type} [Fintype α] [DecidableEq α]

lemma far_eq (C : Family α) (name : Finset α → α) (p : Finset α) :
    PoolChain.midExc C (fun u => some (name u)) p=exceptions C p (name p) := by
  ext q; simp [PoolChain.midExc,PoolChain.exc,exceptions]; tauto
lemma window_card (k L : ℕ) (ev : Fintype.card α=2*k) :
    #(window (α:=α) k L) ≤ (L+1)*(Fintype.card α).choose k := by
  let S := window (α:=α) k L
  have incl : S⊆(Icc k (k+L)).biUnion (fun i => powersetCard i (univ : Finset α)) := by
    intro p hp; obtain ⟨_,lo,hi⟩ := mem_filter.mp hp
    exact mem_biUnion.mpr ⟨#p,mem_Icc.mpr ⟨lo,hi⟩,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩
  apply (card_le_card incl).trans; apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _∈Icc k (k+L),(Fintype.card α).choose k := by
      apply sum_le_sum; intro i _; rw [card_powersetCard,card_univ]
      simpa only [show Fintype.card α/2=k by omega] using (Nat.choose_le_middle (n:=Fintype.card α) (r:=i))
    _ = _ := by simp [Nat.card_Icc]; omega

noncomputable def tax (n D : ℕ) (size potential : ℝ) :=
  1/(n:ℝ)^2*size + (3*log n/D)*potential

theorem band {n k L : ℕ} (ground : Fintype.card α=n) (ev : n=2*k) (big : 1024≤n)
    (large : (threshold B)^100 ≤ n) (sq : L^2 ≤ n) (long : 8*262144 ≤ L) :
    let K : ℝ := n.choose k
    let F := degree n
    let D := n^2/256
    let base := log 2*(K*(1+TerminalPoolCount.constant/n))
    (#((window (α:=α) k L).powerset.filter IntInd):ℝ) ≤
      exp (base+tax n F (4*K) (4*K)+tax n F (4*K) (16*K)+tax n D (((L:ℝ)+1)*K) (((L:ℝ)+1)*K)) := by
  classical
  subst n
  let n := Fintype.card α
  let C := window (α:=α) k L
  let W : Names α := fun p => pᶜ
  let D := n^2/256
  let F := degree n
  let K : ℝ := n.choose k
  let base := log 2*(K*(1+TerminalPoolCount.constant/n))
  have nr : 0<n := by dsimp [n]; omega
  have nr1 : 1 ≤ (n:ℝ) := by exact_mod_cast nr
  have bigD : 0<D := by apply Nat.div_pos _ (by decide); dsimp [n]; nlinarith
  have rootpos := (bounds B n large).zlo
  have bigF : 0<F := Nat.mul_pos nr (pow_pos (by omega) _)
  have smallD : 256*D ≤ n^2 := by dsimp [D]; simpa only [mul_comm] using Nat.div_mul_le_self (n^2) 256
  have nw : Nonempty α := Fintype.card_pos_iff.mp nr
  have ranks (p) (hp : p∈C) : k≤#p ∧ #p≤k+L := (mem_filter.mp hp).2
  have top : k+L<n := by
    have le : 4*L≤n := by dsimp [n]; by_cases h : L≤4 <;> nlinarith
    dsimp [n] at *; omega
  have allNames (p) (hp : p∈C) : (W p).Nonempty := by
    have h : #p<n := (ranks p hp).2.trans_lt top
    by_contra! no
    have he : W p=∅ := no
    have full : p=univ := by simpa [W] using he
    rw [full,card_univ] at h; exact (lt_irrefl _ h)
  have original : C.powerset.filter IntInd = good C W := by
    ext A; rw [mem_good]; simp only [mem_filter,mem_powerset]
    constructor
    · rintro ⟨sub,hi⟩; refine ⟨sub,hi,?_⟩
      intro p hp; obtain ⟨y,ho,hw⟩ := witness A hi p hp ((ranks p (sub hp)).2.trans_lt top)
      exact ⟨y,mem_compl.mpr ho,hw⟩
    · exact fun h => ⟨h.1,h.2.1⟩
  have cost {S : Family α} {U : Names α} {b N P : ℝ} {f : ℕ} (v : ℕ)
      (s : (#S:ℝ) ≤ N) (p : (v:ℝ) ≤ P)
      (h : (#(good S U):ℝ) ≤ exp (b+1/(n:ℝ)^2*#S+3*log n/f*v)) :
      (#(good S U):ℝ) ≤ exp (b+tax n f N P) := by
    apply h.trans; apply exp_le_exp.mpr; unfold tax
    have l := mul_le_mul_of_nonneg_left s (show 0≤1/(n:ℝ)^2 by positivity)
    have r := mul_le_mul_of_nonneg_left p (div_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤3) (log_nonneg nr1)) (Nat.cast_nonneg f))
    linarith only [l,r]
  have cut (S : Family α) (sub : S⊆C)
      (stop : ∀ p∈S,∃ y∈W p,#(exceptions S p y)≤D) :
      (#(good S W):ℝ) ≤ exp (base+tax n F (4*K) (4*K)+tax n F (4*K) (16*K)) := by
    let x := fun p => if h : p∈S then (stop p h).choose else Classical.choice nw
    have spec (p) (hp : p∈S) : x p∈W p ∧ #(exceptions S p (x p))≤D := by simpa [x,hp] using (stop p hp).choose_spec
    have size := CoarsePoolSize.bound S x ev big sq (fun p hp => ranks p (sub hp))
      (fun p hp => mem_compl.mp (spec p hp).1) (fun p hp => by rw [far_eq]; exact (Nat.mul_le_mul_left _ (spec p hp).2).trans smallD)
    have sz : (#S:ℝ)≤4*K := by dsimp [K,n]; exact_mod_cast size
    have credit := CoarseUpperPass.credit_le S W
    have cred : ((CoarseUpperPass.credit S W:ℕ):ℝ)≤16*K := by
      have h : ((CoarseUpperPass.credit S W:ℕ):ℝ)≤4*(#S:ℝ) := by exact_mod_cast credit
      linarith
    apply cost (CoarseUpperPass.credit S W) sz cred
    apply CoarseUpperPass.pass S W bigF nr (fun _ _ _ hy => mem_compl.mp hy)
      (fun p hp => allNames p (sub hp))
    intro T tsub U prop head
    have ts : (#T:ℝ)≤4*K := (Nat.cast_le.mpr (card_le_card tsub)).trans sz
    apply cost (#T) ts ts; apply CoarseLowerPass.pass T U bigF nr
    intro V vsub stop2
    let y := fun p => if h : p∈V then (stop2 p h).choose else Classical.choice nw
    have ys (p) (hp : p∈V) : y p∈U p ∧ #(exceptions V p (y p))≤F :=
      by simpa [y,hp] using (stop2 p hp).choose_spec
    have ne : (good V U).Nonempty := ⟨∅,(mem_good ..).mpr ⟨empty_subset _,by simp [IntInd],by simp⟩⟩
    have cardpos : (0:ℝ)<#(good V U) := by exact_mod_cast ne.card_pos
    apply (log_le_iff_le_exp cardpos).mp
    have b := TerminalPoolCount.count V y (fun p hp => mem_compl.mp ((prop p (vsub hp)).1 (ys p hp).1))
      (good V U) ne (fun A h => ⟨((mem_good ..).mp h).2.1,((mem_good ..).mp h).1⟩)
      rfl ev big large sq long (fun p hp => ranks p (sub (tsub (vsub hp))))
      ((Nat.cast_le.mpr (card_le_card vsub)).trans ts) (fun p hp => by rw [far_eq]; exact (ys p hp).2)
      (fun q hq => by
        apply le_trans _ (head q (vsub hq)); apply card_le_card; intro p hp
        obtain ⟨pv,ss,miss,lo,hi⟩ := mem_filter.mp hp
        exact mem_filter.mpr ⟨vsub pv,⟨ss,lo,hi⟩,fun s => miss (s (ys p pv).1)⟩)
    rw [logb,div_le_iff₀ (show (0:ℝ)<log 2 by positivity)] at b
    simpa only [base,K,n,mul_comm] using b
  have win : (#C:ℝ)≤((L:ℝ)+1)*K := by
    dsimp [C,K,n]; exact_mod_cast window_card (α:=α) k L ev
  change (#(C.powerset.filter IntInd):ℝ) ≤ _
  rw [original]
  apply cost (#C) win win
  exact CoarseLowerPass.pass C W bigD nr cut

end CoarseBandSetup
