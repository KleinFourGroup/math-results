import ClosureSystems.EntropyFibers
import ClosureSystems.WindowHubLeaves

/-! A single window given its actual hub mask. Reveal the selected large
edges, a matching, and charge the other bits by their selected leaf counts. -/
open Finset Real FarStarEntropy ConditionalRowCharge SplitEntropy EntropyFibers WindowHubLeaves LeafMatchingCount
open scoped Classical
namespace WindowLeafCharge
variable {A P Q : Type*} [Fintype A] [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]

lemma bit_fixed (x : A → Bool) (b : Bool) (m : A → ℝ)
    (h : ∀ a, m a≠0 → x a=b) :
    bit (mass (part x false m)) (mass (part x true m))=0 := by
  have zero : mass (part x (!b) m)=0 := by
    apply sum_eq_zero; intro a _
    by_cases hm : m a=0
    · simp [part,hm]
    · cases b <;> simp_all [part]
  cases b <;> simp_all

lemma both (x : A → Bool) (m : A → ℝ) :
    mass (part x false m)+mass (part x true m)=mass m := by
  rw [← mass_add,OrderedWindowEntropy.parts]

lemma symbol_fee (f : A → Finset Q) (u : Finset (Finset Q)) (m : A → ℝ) (hm : ∀ a, 0 ≤ m a)
    (ok : ∀ a, m a≠0 → f a∈u) : potential (atSymbol f m) ≤ mass m*log (#u:ℝ) := by
  rw [← mass_symbol f m]
  apply support_card u (atSymbol f m) (fun s => sum_nonneg (fun a _ => by split <;> simp_all))
  intro b hb; apply sum_eq_zero; intro a _
  by_cases h : m a=0
  · simp [h]
  · have ne : f a≠b := fun e => hb (e ▸ ok a h)
    simp [ne]

theorem conditional (w : P → Q → ℝ) (sel : A → Finset Q) (H : Finset P) (d : ℕ)
    (is : List Q) (m : A → ℝ) (hm : ∀ a, 0 ≤ m a)
    (support : ∀ a, m a≠0 → hub w (sel a)=H)
    (v c e : Q → ℝ) {B : ℝ} (hB : 0 ≤ B) (bound : ∀ q, v q≤B)
    (vn : ∀ q, 0 ≤ v q) (cn : ∀ q, 0 ≤ c q) (en : ∀ q, 0 ≤ e q)
    (small : ∀ q ∉ large w H d, v q/2 ≤ c q ∧ c q≤v q ∧ 4*(v q-c q)≤e q) :
    ordered (fun q a => decide (q∈sel a)) v is m ≤
      B*(mass m*log (#(matchings (leaves w H) (large w H d)):ℝ))+
      cost c e (fun q a => decide (q∈sel a)) is m*log 2 := by
  let x := fun q a => decide (q∈sel a)
  let f := fun a => sel a ∩ large w H d
  have fee := symbol_fee f (matchings (leaves w H) (large w H d)) m hm (fun a ha => by
    dsimp [f]; rw [← support a ha]; exact matching w (sel a) d)
  have given (b : Finset Q) : ordered x v is (fiber f b m) ≤ cost c e x is (fiber f b m)*log 2 := by
    apply from_bits c e v x is (fiber f b m) (fun a => by unfold fiber; split <;> simp_all)
    intro q _ n hn inc
    have l := mass_nonneg (part_nonneg (x q) false hn)
    have r := mass_nonneg (part_nonneg (x q) true hn)
    by_cases big : q∈large w H d
    · have fixed : ∀ a, n a≠0 → x q a=decide (q∈b) := by
        intro a ha
        have hf : f a=b ∧ m a≠0 := by simpa [fiber] using inc a ha
        simp [x,← hf.1,f,big]
      rw [bit_fixed (x q) _ n fixed,mul_zero]
      exact mul_nonneg (add_nonneg (mul_nonneg (mass_nonneg hn) (cn q)) (mul_nonneg r (en q)))
        (log_nonneg (by norm_num))
    · obtain ⟨lo,hi,le⟩ := small q big
      have z := SmallLeafBit.allowance l r (vn q) lo hi
      rw [both] at z
      apply z.trans
      apply mul_le_mul_of_nonneg_right _ (log_nonneg (by norm_num))
      linarith only [mul_le_mul_of_nonneg_right le r,mul_comm (c q) (mass n),
        mul_comm (e q) (mass (part (x q) true n))]
  have sumc : (∑ b, cost c e x is (fiber f b m))=cost c e x is m := by
    unfold cost
    rw [sum_comm]; apply sum_congr rfl; intro a _
    simp only [fiber,ite_mul,zero_mul]; simp
  have allg := sum_le_sum (s := univ) (fun b _ => given b)
  rw [← sum_mul,sumc] at allg
  exact (reveal x v is m hm hB bound f).trans
    (add_le_add (mul_le_mul_of_nonneg_left fee hB) allg)

end WindowLeafCharge
