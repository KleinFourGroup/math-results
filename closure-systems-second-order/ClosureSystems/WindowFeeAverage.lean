import ClosureSystems.AtWindowGlobal
import ClosureSystems.AtypicalWindowSum
import ClosureSystems.WindowAveraging

/-! Explicit sum of all deterministic local errors. The terms use lower
and upper rank multiplicities, the number of windows, and the multiplicity
of a true codimension-two core. -/
open Finset Real RestrictedWindowOrder WindowHubTransfer WindowCoverWeights WindowSupportBounds
open WindowAveraging CoreFlowMoment WindowLeafPrices AdjacentWindowScale AtWindowGlobal
open scoped Classical
namespace WindowFeeAverage
variable {α : Type} [Fintype α] [DecidableEq α]
variable (P Q : Finset (Finset α)) (w : P → Q → ℝ)

theorem atypTotal {n k : ℕ} (d : Design n k) (valid : d.Valid) (rp : ∀ p∈P, #p=k+1)
    (rq : ∀ q∈Q, #q=k+2) (hw : ∀ p q, 0 ≤ w p q) (cap : ∀ p q, w p q≤d.c)
    (edge : ∀ p q, 0 < w p q → p.val⊆q.val) (b : Q → ℝ) (inc : ∀ q, incoming w q≤1)
    (bl : ∀ q, 3/4≤b q) :
    (∑ U ∈ windows α d.l, (#(atypical P Q w U d.ρ b):ℝ)) ≤
      #Q*(2*((k+2).choose d.l:ℝ)*exp (-((d.j+1:ℕ):ℝ)/(64*d.B^2))) := by
  obtain ⟨_,rank,_,_,_,_,big,capB,_,_,small,_⟩ := valid
  let W := windows α d.l
  let bad := fun U (q : Q) => U⊆q.val ∧ localWeight P Q w (slack P Q w b) d.ρ U q < 1/2
  have eq (U : Finset α) : #(atypical P Q w U d.ρ b)=#(univ.filter (bad U)) := by
    have same : (atypical P Q w U d.ρ b).image (incl Q U)=univ.filter (bad U) := by
      ext q; constructor
      · intro h; obtain ⟨v,hv,rfl⟩ := mem_image.mp h
        have low := (mem_filter.mp hv).2
        rw [weight_eq] at low
        exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp v.property).2,low⟩
      · intro h
        obtain ⟨uq,low⟩ := (mem_filter.mp h).2
        let v : row Q U := ⟨q.val,mem_filter.mpr ⟨q.property,uq⟩⟩
        refine mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
        rw [weight_eq]; exact low
    have inj : Function.Injective (incl Q U) := fun a b eq => Subtype.ext (congrArg (fun q : Q => q.val) eq)
    exact (card_image_of_injective _ inj).symm.trans (congrArg card same)
  have swap : (∑ U ∈ W, #(univ.filter (bad U)))=∑ q, #(W.filter (fun U => bad U q)) := by
    have count {I : Type} (S : Finset I) (f : I → Prop) [DecidablePred f] :
        #(S.filter f)=∑ i ∈ S, if f i then 1 else 0 := by rw [sum_boole, Nat.cast_id]
    simp_rw [count]; rw [sum_comm]
  have atq (q : Q) : (#(W.filter (fun U => bad U q)):ℝ) ≤
      2*((k+2).choose d.l:ℝ)*exp (-((d.j+1:ℕ):ℝ)/(64*d.B^2)) :=
    AtypicalWindowSum.atSite P Q w rp rq (by omega : d.l+(d.j+1)=k+1+1)
      (fun p q ne => edge p q (lt_of_le_of_ne (hw p q) ne.symm)) hw big
      (fun p q => (mul_le_mul_of_nonneg_left (cap p q) (by positivity)).trans capB)
      inc b bl (Nat.succ_pos _) small q
  simp_rw [eq]; change (∑ U ∈ W, (#(univ.filter (bad U)):ℝ)) ≤ _
  rw [← Nat.cast_sum,swap,Nat.cast_sum]
  simpa using sum_le_sum (s := univ) (fun q _ => atq q)

noncomputable def fixed (a n : ℕ) := log 2+log ((a:ℝ)*n)
noncomputable def perLower (a n : ℕ) := 2/(a:ℝ)*log 2+4/(a:ℝ)^2*log n*log ((a:ℝ)*n)+1/(a:ℝ)^2
lemma fee_eq (v a n : ℕ) : BooleanLeafMatching.fee v a n=fixed a n+perLower a n*v := by
  unfold BooleanLeafMatching.fee fixed perLower; ring

noncomputable def adviceFactor {n k : ℕ} (d : Design n k) (N : ℕ) :=
  4*(2*(N:ℝ)*d.u+d.c+d.c^2*N*d.g+d.c^2*(N:ℝ)^2/(d.j+1))
noncomputable def rawError {n k : ℕ} (d : Design n k) (N p q lsites : ℕ) :=
  d.V*(fixed d.cut n*(N.choose d.l:ℝ)+perLower d.cut n*((k+1).choose d.l:ℝ)*p)+
  4*(d.ρ*d.c+d.η*d.B)*((k+1).choose d.l:ℝ)*p*log 2+
  d.V*(((k+1).choose d.l:ℝ)*lsites*exp (-d.t)+
    ((k+1).choose d.l:ℝ)*q*adviceFactor d N*log 2+
    (k.choose d.l:ℝ)*(N.choose k:ℝ)*((d.draws:ℝ)*log 2+4/n))+
  d.V*(q*(2*((k+2).choose d.l:ℝ)*exp (-((d.j+1:ℕ):ℝ)/(64*d.B^2))))*log 2

theorem total {n k : ℕ} (d : Design n k) (valid : d.Valid) (rp : ∀ p∈P, #p=k+1)
    (rq : ∀ q∈Q, #q=k+2) (hw : ∀ p q, 0 ≤ w p q) (cap : ∀ p q, w p q≤d.c)
    (edge : ∀ p q, 0 < w p q → p.val⊆q.val) (b : Q → ℝ) (inc : ∀ q, incoming w q≤1)
    (bl : ∀ q, 3/4≤b q) (rowCap : ∀ p, outgoing w p≤1) :
    (∑ U ∈ windows α d.l, fee P Q w d U b) ≤
      rawError d (Fintype.card α) #P #Q #(light P Q w) := by
  have low := rowCards P rp d.l
  have ll := restricted P rp d.l (light P Q w)
  have core := coreCards (α := α) k d.l
  have bad := atypTotal P Q w d valid rp rq hw cap edge b inc bl
  obtain ⟨_,rank,_,_,hu,hc,hB,_⟩ := valid
  have miss := GlobalWindowAdvice.bound P Q w (saturated P Q w) d.rescale.le hu hc rp rq rank
    hw cap inc rowCap edge (fun p hp => (mem_filter.mp hp).2.le) (g := d.g)
  have vp : 0 ≤ d.V := by unfold Design.V; linarith
  have lp : 0 ≤ log (2:ℝ) := log_nonneg (by norm_num)
  have bb := mul_le_mul_of_nonneg_left bad (mul_nonneg vp lp)
  have mm := mul_le_mul_of_nonneg_left miss (mul_nonneg vp lp)
  simp only [fee,fee_eq,sum_add_distrib,← mul_sum,← sum_mul,sum_const,nsmul_eq_mul,low,ll,core]
  have cw : #(windows α d.l)=(Fintype.card α).choose d.l := by simp [windows]
  rw [cw]; unfold rawError adviceFactor
  linarith only [bb,mm]

end WindowFeeAverage
