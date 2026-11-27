import ClosureSystems.SplitEntropy

/-!
# Paying for a revealed finite symbol in weighted row entropy

A binary row is exposed in a prescribed order; each leaf carries nonnegative masses
for the possible symbols. The masses need not sum to one. If all bit weights are at
most B, learning the symbol costs at most B times its Shannon entropy. If, conditional
on that symbol, only certain bits can be one, their remaining cost is at most their
total allowed weight times the mass of that symbol. In particular symbols can label an
allowed star and one further symbol can denote an incompatible pattern.
-/

open Finset Real SplitEntropy
namespace WeightedRowReveal

inductive Row (ι σ : Type*) : List ι → Type _ where
  | leaf (m : σ → ℝ) : Row ι σ []
  | step {tail : List ι} (i : ι) (l r : Row ι σ tail) : Row ι σ (i :: tail)

variable {ι σ : Type*} [Fintype σ]

def vector {is : List ι} : Row ι σ is → σ → ℝ
  | .leaf m => m
  | .step _ l r => vector l + vector r

def Valid {is : List ι} : Row ι σ is → Prop
  | .leaf m => ∀ s, 0 ≤ m s
  | .step _ l r => Valid l ∧ Valid r

omit [Fintype σ] in
lemma vector_nonnegative {is : List ι} (T : Row ι σ is) (h : Valid T) :
    ∀ s, 0 ≤ vector T s := by
  induction T with
  | leaf m => exact h
  | step i l r hl hr => exact fun s => add_nonneg (hl h.1 s) (hr h.2 s)

noncomputable def charge (w : ι → ℝ) {is : List ι} : Row ι σ is → ℝ
  | .leaf _ => 0
  | .step i l r =>
    w i * bit (mass (vector l)) (mass (vector r)) + charge w l + charge w r

noncomputable def givenCharge (w : ι → ℝ) {is : List ι} : Row ι σ is → ℝ
  | .leaf _ => 0
  | .step i l r =>
    w i * (∑ s, bit (vector l s) (vector r s)) + givenCharge w l + givenCharge w r

def Allowed (ok : ι → σ → Bool) {is : List ι} : Row ι σ is → Prop
  | .leaf _ => True
  | .step i l r =>
    (∀ s, ok i s = false → vector r s = 0) ∧ Allowed ok l ∧ Allowed ok r

def permitted (w : ι → ℝ) (ok : ι → σ → Bool) : List ι → σ → ℝ
  | [], _ => 0
  | i :: rest, s => (if ok i s then w i else 0) + permitted w ok rest s

/-- Weighted chain-rule loss from revealing a symbol, in nats. -/
theorem reveal (w : ι → ℝ) {B : ℝ} (hB : 0 ≤ B) (hw : ∀ i, w i ≤ B)
    {is : List ι} (T : Row ι σ is) (hT : Valid T) :
    charge w T ≤ B * potential (vector T) + givenCharge w T := by
  induction T with
  | leaf m => exact (mul_nonneg hB (potential_nonneg hT)).trans_eq (add_zero _).symm
  | step i l r ihl ihr =>
    have hmi := grouped_bit (vector l) (vector r)
      (vector_nonnegative l hT.1) (vector_nonnegative r hT.2)
    have hprice := mul_le_mul_of_nonneg_right (hw i) (sub_nonneg.mpr hmi)
    have hsplit := potential_split (vector l) (vector r)
    dsimp only [charge, vector, givenCharge]
    nlinarith [ihl hT.1, ihr hT.2, congrArg (fun x : ℝ => B * x) hsplit]

/-- Conditional on a symbol, a bit forced to zero costs exactly zero. -/
theorem given_le_permitted (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (ok : ι → σ → Bool)
    {is : List ι} (T : Row ι σ is) (hT : Valid T) (h : Allowed ok T) :
    givenCharge w T ≤ log 2 * ∑ s, vector T s * permitted w ok is s := by
  induction T with
  | leaf m => simp [givenCharge, permitted]
  | @step rest i l r il ir =>
    have hsplit : w i * (∑ s, bit (vector l s) (vector r s)) ≤
        log 2 * ∑ s, (vector l s + vector r s) * (if ok i s then w i else 0) := by
      rw [mul_sum, mul_sum]
      apply sum_le_sum
      intro s _
      cases e : ok i s with
      | false => simp [h.1 s e]
      | true =>
        simp only [↓reduceIte]
        have hh := mul_le_mul_of_nonneg_left (bit_le_log_two
          (vector_nonnegative l hT.1 s) (vector_nonnegative r hT.2 s)) (hw i)
        linarith
    have identity : (∑ s, vector (.step i l r) s * permitted w ok (i :: rest) s) =
        (∑ s, (vector l s + vector r s) * (if ok i s then w i else 0)) +
        (∑ s, vector l s * permitted w ok rest s) +
        ∑ s, vector r s * permitted w ok rest s := by
      simp only [vector, Pi.add_apply, permitted, mul_add, add_mul, sum_add_distrib]
      ring
    rw [identity]
    dsimp only [givenCharge]
    linarith [il hT.1 h.2.1, ir hT.2 h.2.2]

/-- Full cost in bits: a largest-weight reveal plus the remaining allowed star weights. -/
theorem weighted_reveal [Nonempty σ] (w : ι → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hw : ∀ i, 0 ≤ w i) (hmax : ∀ i, w i ≤ B) (ok : ι → σ → Bool)
    {is : List ι} (T : Row ι σ is) (hT : Valid T) (h : Allowed ok T) :
    charge w T / log 2 ≤
      B * mass (vector T) * logb 2 (Fintype.card σ) +
      ∑ s, vector T s * permitted w ok is s := by
  have hp := mul_le_mul_of_nonneg_left (potential_le_log_card (vector_nonnegative T hT)) hB
  have hx := reveal w hB hmax T hT
  have hy := given_le_permitted w hw ok T hT h
  have hlog : 0 < log 2 := log_pos (by norm_num)
  rw [logb, div_le_iff₀ hlog]
  field_simp
  nlinarith

end WeightedRowReveal

