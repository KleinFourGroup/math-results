import ClosureSystems.AssignedCoreReserve
import ClosureSystems.MaskPieceEntropy
import ClosureSystems.EntropyLawCanonical

/-! Price the entire local mask, with the mixed-column reserve computed from
the very same mask in every outcome. All logarithms are natural. -/
open Finset Real SplitEntropy FarStarEntropy WindowHubLeaves WindowLeafPrices CoreGroupEntropy
open scoped Classical
namespace WindowMaskPayment
variable {A P Q Z : Type} [Fintype A] [Fintype P] [Fintype Q] [Fintype Z] [DecidableEq P]

theorem payment (z : P → Q → ℝ) (mask : A → Finset P) (m : A → ℝ) (hm : ∀ a, 0 ≤ m a)
    (L D : Finset P) (C : Z → Finset P) (G : (i : Z) → Finset (C i)) (N : (i : Z) → C i → Finset (C i))
    (uniq : Function.Injective (fun a : (i : Z) × G i => a.2.val.val))
    (covered : ∀ a p, p∈mask a → p∈L ∨ p∈D ∨ ∃ i, ∃ v : G i, v.val.val=p)
    {n j g s : ℕ} {V t u η : ℝ} (hn : 2 ≤ n) (hg : 0 < g) (hu : 0 < u) (hV : 0 ≤ V)
    (hz : ∀ p q, 0 ≤ z p q) (width : ∀ q, #(univ.filter (fun p => 0 < z p q)) ≤ s)
    (car : ∀ i, #(C i) ≤ n) (deg : ∀ i, ∀ v ∈ G i, g ≤ #(N i v))
    (head : ∀ i, ∀ p ∈ G i, ∀ b ∈ N i p, ∃ q, u ≤ z p.val q ∧ u ≤ z b.val q)
    (sample : 4*(n:ℝ)*log n ≤ (j:ℝ)*g)
    (scale : V*((2*log n)/(g:ℝ))*(2*s) ≤ u*(η*log 2)) :
    V*potential (atSymbol mask m) ≤
    V*(mass m*((#L:ℝ)*exp (-t)+(#D:ℝ)*log 2+Fintype.card Z*((j:ℝ)*log 2+4/n)))+
    V*t*(∑ a, m a*(#(L ∩ mask a):ℝ))+
    (∑ a, m a*(∑ q, retained z (mask a) η q))*log 2 := by
  let read := fun i H => groupRead (C i) (G i) H
  let coeff := (2*log n)/(g:ℝ)
  have cp : 0 ≤ coeff := div_nonneg (mul_nonneg (by norm_num) (log_nonneg (by exact_mod_cast (show 1≤n by omega)))) (by positivity)
  have sep (a b : A) (_ : m a≠0) (_ : m b≠0)
      (left : ∀ p∈L, p∈mask a ↔ p∈mask b) (ad : ∀ p∈D, p∈mask a ↔ p∈mask b)
      (core : ∀ i, read i (mask a)=read i (mask b)) : mask a=mask b := by
    ext p
    have atCore (i : Z) (v : G i) : v.val.val∈mask a ↔ v.val.val∈mask b := by
      have e := congrFun (core i) v
      change decide (v.val.val∈mask a)=decide (v.val.val∈mask b) at e
      by_cases x : v.val.val∈mask a <;> by_cases y : v.val.val∈mask b <;> simp [x,y] at e ⊢
    constructor
    · intro hp; rcases covered a p hp with h|h|⟨i,v,rfl⟩
      · exact (left p h).mp hp
      · exact (ad p h).mp hp
      · exact (atCore i v).mp hp
    · intro hp; rcases covered b p hp with h|h|⟨i,v,rfl⟩
      · exact (left p h).mpr hp
      · exact (ad p h).mpr hp
      · exact (atCore i v).mpr hp
  have bits := MaskPieceEntropy.pieces mask m hm L D read sep t
  have cs := sum_le_sum (s := (univ : Finset Z)) (fun i _ =>
    fee (C i) (G i) (N i) mask m hm hn (car i) hg (deg i) sample)
  have agg : (∑ i, ∑ a, m a*count (C i) (G i) (N i) (mask a))=
      ∑ a, m a*(∑ i, count (C i) (G i) (N i) (mask a)) := by rw [sum_comm]; simp only [mul_sum]
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,agg] at cs
  have grant (a : A) : V*coeff*(∑ i, count (C i) (G i) (N i) (mask a)) ≤
      (∑ q, retained z (mask a) η q)*log 2 := by
    let H := mask a
    let total := ∑ q, if (leaves z H q).Nonempty then inHub z H q else 0
    have nn : 0 ≤ total := sum_nonneg (fun q _ => by split; exact sum_nonneg (fun p _ => hz p q); exact le_rfl)
    have reserve := AssignedCoreReserve.assigned z hu H hz s width C G N uniq head
    have ex : (∑ q, retained z H η q)=η*total := by
      rw [mul_sum]; apply sum_congr rfl; intro q _
      by_cases h : (leaves z H q).Nonempty <;> simp [retained,h]
    change _ ≤ (∑ q, retained z H η q)*log 2; rw [ex]
    apply le_of_mul_le_mul_left _ hu
    have a1 := mul_le_mul_of_nonneg_left reserve (mul_nonneg hV cp)
    have a2 := mul_le_mul_of_nonneg_right scale nn
    change u*(∑ i, count (C i) (G i) (N i) H) ≤ 2*s*total at reserve
    change V*coeff*(u*(∑ i, count (C i) (G i) (N i) H)) ≤ V*coeff*(2*s*total) at a1
    change V*coeff*(2*s)*total ≤ u*(η*log 2)*total at a2
    linarith only [a1,a2]
  have grants := sum_le_sum (s := univ) (fun a _ => mul_le_mul_of_nonneg_left (grant a) (hm a))
  have pull (f : A → ℝ) (b : ℝ) : (∑ a, m a*(b*f a))=b*(∑ a, m a*f a) := by
    simp only [mul_left_comm (m _) b,← mul_sum]
  simp_rw [pull] at grants
  have rr (a : A) : m a*((∑ q, retained z (mask a) η q)*log 2)=m a*(∑ q, retained z (mask a) η q)*log 2 := by ring
  simp_rw [rr] at grants; rw [← sum_mul] at grants
  have b1 := mul_le_mul_of_nonneg_left bits hV
  have b2 := mul_le_mul_of_nonneg_left cs hV
  dsimp only [coeff] at grants
  simp only [read,EntropyLawCanonical.eq_law] at b1 b2 ⊢
  linarith only [b1,b2,grants]

end WindowMaskPayment
