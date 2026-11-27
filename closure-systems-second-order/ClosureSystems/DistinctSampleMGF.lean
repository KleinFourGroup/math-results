import Mathlib

/-! For any nonnegative weights the sum of products over size-s subsets,
times s!, is at most the s-th power of the total weight. This controls
sampling without replacement even for nonidentical facet weights. -/
open Finset Real
open scoped Classical
namespace DistinctSampleMGF
variable {V : Type*} [DecidableEq V]

noncomputable def elementary (S : Finset V) (s : ℕ) (w : V → ℝ) :=
  ∑ T ∈ S.powersetCard s, ∏ v ∈ T, w v

lemma step (S : Finset V) {x : V} (hx : x∉S) (s : ℕ) (w : V → ℝ) :
    elementary (insert x S) (s+1) w = elementary S (s+1) w + w x*elementary S s w := by
  have absent {T : Finset V} {j : ℕ} (hT : T ∈ S.powersetCard j) : x∉T := fun mem => hx ((mem_powersetCard.mp hT).1 mem)
  have dj : Disjoint (S.powersetCard (s+1)) ((S.powersetCard s).image (insert x)) := by
    rw [Finset.disjoint_left]
    intro T hT ins
    obtain ⟨U,_,rfl⟩ := mem_image.mp ins
    exact absent hT (mem_insert_self ..)
  unfold elementary
  rw [powersetCard_succ_insert hx,sum_union dj,sum_image, mul_sum]
  · congr 1; apply sum_congr rfl; intro T hT; rw [prod_insert (absent hT)]
  · intro T hT U hU eq
    simpa [erase_insert (absent hT),erase_insert (absent hU)] using congrArg (fun A : Finset V => A.erase x) eq

lemma tangent {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (s : ℕ) :
    a^(s+1)+(s+1:ℕ)*b*a^s ≤ (a+b)^(s+1) := by
  simpa [mul_right_comm] using pow_add_mul_le_add_pow ha (by linarith : 0≤2*a+b) (s+1)

theorem bound (S : Finset V) (w : V → ℝ) (hw : ∀ x, 0≤w x) (s : ℕ) :
    (s.factorial:ℝ)*elementary S s w ≤ (∑ v ∈ S, w v)^s := by
  induction S using Finset.induction_on generalizing s with
  | empty =>
    cases s with
    | zero => simp [elementary,powersetCard_zero]
    | succ s => simp [elementary,powersetCard_eq_empty.mpr (by simp : #(∅ : Finset V)<s+1)]
  | @insert x S hx ih =>
    cases s with
    | zero => simp [elementary,powersetCard_zero]
    | succ s =>
      rw [step S hx,sum_insert hx]
      have h := ih (s+1)
      have h' := mul_le_mul_of_nonneg_left (ih s) (mul_nonneg (by positivity : 0≤(s:ℝ)+1) (hw x))
      have t := tangent (sum_nonneg (s := S) (fun v _ => hw v)) (hw x) s
      rw [add_comm (∑ v ∈ S, w v) (w x)] at t
      apply le_trans _ t
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ] at h ⊢
      linarith only [h,h']

end DistinctSampleMGF
