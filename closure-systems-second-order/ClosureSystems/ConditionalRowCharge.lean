import ClosureSystems.OrderedWindowEntropy
import ClosureSystems.SmallLeafBit

/-! Reveal a finite symbol before pricing an ordered row. Conditional
on it, a bit that is already known costs zero, and a bit with an
allowance at least half its weight charges only its selected mass. -/
open Finset Real FarStarEntropy WeightedRowReveal SplitEntropy
open scoped Classical
namespace ConditionalRowCharge
variable {I A S : Type*} [Fintype A] [Fintype S] [DecidableEq S]

noncomputable def fiber (f : A → S) (s : S) (m : A → ℝ) (i : A) := if f i=s then m i else 0

lemma fiber_part (f : A → S) (s : S) (m : A → ℝ) (x : A → Bool) (b : Bool) :
    fiber f s (part x b m)=part x b (fiber f s m) := by
  funext i; by_cases h : f i=s <;> by_cases v : x i=b <;> simp [fiber,part,h,v]

lemma fiber_mass (f : A → S) (s : S) (m : A → ℝ) :
    mass (fiber f s m)=atSymbol f m s := rfl

theorem conditional (x : I → A → Bool) (w : I → ℝ) (is : List I) (m : A → ℝ)
    (f : A → S) : givenCharge w (tree x f is m)=∑ s, ordered x w is (fiber f s m) := by
  induction is generalizing m with
  | nil => simp [tree,givenCharge,ordered]
  | cons i is ih =>
    simp only [tree,givenCharge,ordered,vector_tree,ih,← fiber_part,fiber_mass,sum_add_distrib,mul_sum]

theorem reveal (x : I → A → Bool) (w : I → ℝ) (is : List I) (m : A → ℝ)
    (hm : ∀ a, 0 ≤ m a) {B : ℝ} (hB : 0 ≤ B) (hw : ∀ i, w i ≤ B) (f : A → S) :
    ordered x w is m ≤ B*potential (atSymbol f m)+∑ s, ordered x w is (fiber f s m) := by
  have h := WeightedRowReveal.reveal w hB hw (tree x f is m) (valid_tree x f is m hm)
  rwa [charge_tree,vector_tree,conditional] at h

noncomputable def cost (c e : I → ℝ) (x : I → A → Bool) (is : List I) (m : A → ℝ) :=
  ∑ a, m a*((is.map (fun i => c i + if x i a then e i else 0)).sum)

lemma cost_cons (c e : I → ℝ) (x : I → A → Bool) (i : I) (is : List I) (m : A → ℝ) :
    cost c e x (i::is) m = mass m*c i+mass (part (x i) true m)*e i+
      cost c e x is (part (x i) false m)+cost c e x is (part (x i) true m) := by
  unfold cost mass
  simp only [List.map_cons,List.sum_cons,sum_mul,← sum_add_distrib]
  apply sum_congr rfl; intro a _
  cases h : x i a <;> simp [part,h] <;> ring

theorem from_bits (c e w : I → ℝ) (x : I → A → Bool) (is : List I) (m : A → ℝ)
    (hm : ∀ a, 0 ≤ m a)
    (perBit : ∀ i ∈ is, ∀ n : A → ℝ, (∀ a, 0 ≤ n a) → (∀ a, n a≠0 → m a≠0) →
      w i*bit (mass (part (x i) false n)) (mass (part (x i) true n)) ≤
      (mass n*c i+mass (part (x i) true n)*e i)*log 2) :
    ordered x w is m ≤ cost c e x is m*log 2 := by
  induction is generalizing m with
  | nil => simp [ordered,cost]
  | cons i is ih =>
    have shrink (b : Bool) (a : A) : part (x i) b m a≠0 → m a≠0 := by simp [part]
    have next (b : Bool) : ordered x w is (part (x i) b m) ≤ cost c e x is (part (x i) b m)*log 2 := by
      apply ih _ (part_nonneg _ _ hm)
      intro q hq n hn supp
      exact perBit q (List.mem_cons_of_mem _ hq) n hn (fun a ha => shrink b a (supp a ha))
    have head := perBit i (List.mem_cons_self ..) m hm (fun _ h => h)
    rw [ordered,cost_cons]
    linarith only [head,next false,next true]

end ConditionalRowCharge
