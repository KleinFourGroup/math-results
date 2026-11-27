import ClosureSystems.WindowLeafPrices
import ClosureSystems.WindowLeafCharge

/-! The local weighted entropy is paid with slack, hub inflow and explicit
errors. A positive reserve remains at every mixed column for pricing the mask.
The matching count uses the actual nonhub leaf sets at the revealed mask. -/
open Finset Real WindowHubLeaves WindowLeafPrices FarStarEntropy SplitEntropy ConditionalRowCharge
open scoped Classical
namespace WindowEntropyBudget
variable {P Q A : Type*} [Fintype P] [Fintype Q] [Fintype A] [DecidableEq P] [DecidableEq Q]

lemma sum_list {I : Type*} [DecidableEq I] (f : I → ℝ) (is : List I) (nd : is.Nodup) :
    (is.map f).sum=∑ i ∈ is.toFinset, f i := by
  induction is with
  | nil => simp
  | cons i is ih =>
    obtain ⟨nm,nn⟩ := List.nodup_cons.mp nd
    simp [nm,ih nn]

noncomputable def remainder (z : P → Q → ℝ) (H : Finset P) (slack : Q → ℝ) (η V : ℝ) :=
  ∑ q, (slack q+inHub z H q-retained z H η q +
    if weight z slack q < 1/2 then V else 0)

lemma point (z : P → Q → ℝ) (H : Finset P) (slack : Q → ℝ) {η V : ℝ}
    (hz : ∀ p q, 0 ≤ z p q) (hs : ∀ q, 0 ≤ slack q) (he : η≤1)
    (bound : ∀ q, weight z slack q≤V) (q : Q) :
    price z H slack η q ≤ slack q+inHub z H q-retained z H η q +
      if weight z slack q < 1/2 then V else 0 := by
  unfold price; split_ifs with h
  · have nn : 0 ≤ inHub z H q := sum_nonneg (fun p _ => hz p q)
    have sub : retained z H η q ≤ inHub z H q := by
      unfold retained; split
      · simpa using mul_le_mul_of_nonneg_right he nn
      · exact nn
    linarith only [bound q,hs q,sub]
  · simp

theorem budget (z : P → Q → ℝ) (slack : Q → ℝ) (sel : A → Finset Q)
    (is : List Q) (nd : is.Nodup) (allq : is.toFinset=univ) (m : A → ℝ) (hm : ∀ a, 0 ≤ m a)
    (d : ℕ) {η C B V F : ℝ} (hz : ∀ p q, 0 ≤ z p q) (entry : ∀ p q, z p q≤C)
    (col : ∀ q, (∑ p, z p q)≤B) (hs : ∀ q, 0 ≤ slack q)
    (bound : ∀ q, weight z slack q≤V) (hV : 0 ≤ V)
    (he : 0 ≤ η) (he1 : η≤1) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (scale : C*d+η*B≤1/4)
    (matchFee : ∀ H : Finset P,
      log (#(LeafMatchingCount.matchings (leaves z H) (large z H d)):ℝ)≤F) :
    ordered (fun q a => decide (q∈sel a)) (weight z slack) is m ≤
      V*potential (atSymbol (fun a => hub z (sel a)) m)+
      mass m*(V*F+4*(C+η*B)*Fintype.card P*log 2)+
      (∑ a, m a*remainder z (hub z (sel a)) slack η V)*log 2 := by
  let f := fun a => hub z (sel a)
  let x := fun q a => decide (q∈sel a)
  let E := 4*(C+η*B)
  have En : 0 ≤ E := by dsimp [E]; positivity
  have one (H : Finset P) : ordered x (weight z slack) is (fiber f H m) ≤
      mass (fiber f H m)*(V*F+E*Fintype.card P*log 2)+
      (∑ a, fiber f H m a*remainder z H slack η V)*log 2 := by
    let n := fiber f H m
    have nn (a : A) : 0 ≤ n a := by dsimp [n,fiber]; split <;> simp_all
    have supp (a : A) (ha : n a≠0) : hub z (sel a)=H := by
      have e : f a=H ∧ m a≠0 := by simpa [n,fiber] using ha
      exact e.1
    let e := fun q => E*#(leaves z H q)
    let c := price z H slack η
    let v := weight z slack
    have vp (q : Q) : 0 ≤ v q := add_nonneg (hs q) (sum_nonneg (fun p _ => hz p q))
    have pr := prices z H slack d hz entry col hs he he1 hC hB scale
    have cc := WindowLeafCharge.conditional z sel H d is n nn supp v c e hV bound vp
      (fun q => (pr q).1) (fun q => mul_nonneg En (by positivity))
      (fun q h => ⟨(pr q).2.2.1 h,(pr q).2.1,(pr q).2.2.2⟩)
    have fees (a : A) (ha : n a≠0) :
        (is.map (fun q => c q + if x q a then e q else 0)).sum ≤
        remainder z H slack η V+E*Fintype.card P := by
      rw [sum_list _ is nd,allq,sum_add_distrib]
      apply add_le_add (sum_le_sum (fun q _ => point z H slack hz hs he1 bound q))
      simp only [x,decide_eq_true_eq]
      rw [← sum_filter]
      have eq : univ.filter (fun q => q∈sel a)=sel a := by ext; simp
      rw [eq]; dsimp [e]; rw [← mul_sum,← Nat.cast_sum,← supp a ha]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast total_leaves z (sel a)) En
    have cs : cost c e x is n ≤ ∑ a, n a*(remainder z H slack η V+E*Fintype.card P) := by
      apply sum_le_sum; intro a _
      by_cases h : n a=0
      · simp [h]
      · exact mul_le_mul_of_nonneg_left (fees a h) (nn a)
    have mc := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (matchFee H) (mass_nonneg nn)) hV
    have ls := mul_le_mul_of_nonneg_right cs (log_nonneg (by norm_num : (1:ℝ)≤2))
    simp only [mul_add,sum_add_distrib,← sum_mul] at ls
    change ordered x v is n ≤ mass n*(V*F+E*Fintype.card P*log 2)+(∑ a, n a*remainder z H slack η V)*log 2
    rw [← sum_mul]
    change ordered x v is n ≤ _ at cc
    dsimp only [x] at ls
    dsimp only [x]
    unfold mass at mc cc ⊢
    dsimp only [x] at cc
    linarith only [cc,mc,ls]
  have total := sum_le_sum (s := univ) (fun H _ => one H)
  simp only [sum_add_distrib,← sum_mul] at total
  have sm : (∑ H, mass (fiber f H m))=mass m := mass_symbol f m
  have changeH : (∑ H, ∑ a, fiber f H m a*remainder z H slack η V)=
      ∑ a, m a*remainder z (f a) slack η V := by
    rw [sum_comm]; apply sum_congr rfl; intro a _
    simp only [fiber,ite_mul,zero_mul]; simp
  simp_rw [← sum_mul] at changeH
  rw [sm,changeH] at total
  change ordered x (weight z slack) is m ≤ V*potential (atSymbol f m)+mass m*(V*F+E*Fintype.card P*log 2)+_
  exact (reveal x (weight z slack) is m hm hV bound f).trans (by linarith only [total])

end WindowEntropyBudget
