import ClosureSystems.FarStarEntropy

/-! Weighted chain entropy on a full row is bounded by local rows when
their nonnegative weights cover each bit. Removing earlier observations
increases the entropy of a later bit. All laws are unnormalized. -/
open Finset Real FarStarEntropy SplitEntropy
open scoped Classical
namespace OrderedWindowEntropy
variable {I A J : Type*} [Fintype A]

lemma bit_join {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    bit a b+bit c d ≤ bit (a+c) (b+d) := by
  let l := fun x : Bool => if x then c else a
  let r := fun x : Bool => if x then d else b
  have h := grouped_bit l r (fun x => by cases x <;> simp [l,ha,hc]) (fun x => by cases x <;> simp [r,hb,hd])
  simpa [l,r,mass,Fintype.sum_bool,add_comm] using h

lemma part_add (x : A → Bool) (v : Bool) (a b : A → ℝ) :
    part x v (a+b)=part x v a+part x v b := by
  funext i; simp [part]; split <;> simp

lemma parts (x : A → Bool) (m : A → ℝ) : part x false m+part x true m=m := by
  funext i; cases h : x i <;> simp [part,h]

theorem join (x : I → A → Bool) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (is : List I)
    (m n : A → ℝ) (hm : ∀ a, 0 ≤ m a) (hn : ∀ a, 0 ≤ n a) :
    ordered x w is m+ordered x w is n ≤ ordered x w is (m+n) := by
  induction is generalizing m n with
  | nil => simp [ordered]
  | cons i rest ih =>
    let branch := fun (b : Bool) => ih (part (x i) b m) (part (x i) b n)
      (part_nonneg (x i) b hm) (part_nonneg (x i) b hn)
    have fees := mul_le_mul_of_nonneg_left (bit_join
      (mass_nonneg (part_nonneg (x i) false hm)) (mass_nonneg (part_nonneg (x i) true hm))
      (mass_nonneg (part_nonneg (x i) false hn)) (mass_nonneg (part_nonneg (x i) true hn))) (hw i)
    simp only [ordered,part_add,mass_add]
    linarith only [fees,branch false,branch true]

theorem restrict (x : I → A → Bool) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (keep : I → Bool)
    (is : List I) (m : A → ℝ) (hm : ∀ a, 0 ≤ m a) :
    ordered x (fun i => if keep i then w i else 0) is m ≤ ordered x w (is.filter keep) m := by
  induction is generalizing m with
  | nil => simp [ordered]
  | cons i rest ih =>
    let branch := fun (b : Bool) => ih (part (x i) b m) (part_nonneg (x i) b hm)
    cases h : keep i with
    | false =>
      simpa [ordered,List.filter_cons,h,parts] using (add_le_add (branch false) (branch true)).trans
        (join x w hw _ _ _ (part_nonneg (x i) false hm) (part_nonneg (x i) true hm))
    | true =>
      simp [ordered,List.filter_cons,h]
      linarith only [branch false,branch true]

lemma weights_sum (U : Finset J) (w : J → I → ℝ) (x : I → A → Bool) (is : List I) (m : A → ℝ) :
    ordered x (fun i => ∑ j ∈ U, w j i) is m=∑ j ∈ U, ordered x (w j) is m := by
  induction is generalizing m with
  | nil => simp [ordered]
  | cons i rest ih => simp [ordered,ih,sum_mul,sum_add_distrib]

lemma weights_scale (c : ℝ) (w : I → ℝ) (x : I → A → Bool) (is : List I) (m : A → ℝ) :
    ordered x (fun i => c*w i) is m=c*ordered x w is m := by
  induction is generalizing m with
  | nil => simp [ordered]
  | cons i rest ih => simp [ordered,ih,mul_add,mul_assoc]

theorem cover (U : Finset J) (keep : J → I → Bool) (v : J → I → ℝ)
    (hv : ∀ j i, 0 ≤ v j i) (b : I → ℝ) (c : ℝ)
    (eq : ∀ i, (∑ j ∈ U, if keep j i then v j i else 0)=c*b i)
    (x : I → A → Bool) (is : List I) (m : A → ℝ) (hm : ∀ a, 0 ≤ m a) :
    c*ordered x b is m ≤ ∑ j ∈ U, ordered x (v j) (is.filter (keep j)) m := by
  rw [← weights_scale]
  simp_rw [← eq]
  rw [weights_sum]
  exact sum_le_sum (fun j _ => restrict x (v j) (hv j) (keep j) is m hm)

end OrderedWindowEntropy
