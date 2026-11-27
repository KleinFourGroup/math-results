import ClosureSystems.EntropyFibers

/-! Subadditivity and one-bit prices for deterministic observations of an
arbitrary finite source. Observations can have different finite codomains. -/
open Finset Real FarStarEntropy EntropyFibers SplitEntropy
open scoped Classical
namespace EntropyObservations
variable {A B T : Type*} [Fintype A] [Fintype B] [Fintype T]

theorem composition (g : B → T) (f : A → B) (m : A → ℝ) :
    atSymbol g (atSymbol f m)=atSymbol (fun a => g (f a)) m := by
  funext t; unfold atSymbol
  have dist (b : B) : (if g b=t then ∑ a, if f a=b then m a else 0 else 0)=
      ∑ a, if f a=b then (if g (f a)=t then m a else 0) else 0 := by
    by_cases h : g b=t
    · rw [if_pos h]; apply sum_congr rfl; intro a _
      by_cases e : f a=b <;> simp [e,h]
    · rw [if_neg h]; symm; apply sum_eq_zero; intro a _
      by_cases e : f a=b <;> simp [e,h]
  simp_rw [dist]; rw [sum_comm]; simp

theorem observes {I : Type*} {Y : I → Type*} [∀ i, Fintype (Y i)]
    (read : (i : I) → B → Y i) (is : List I) (f : A → B) (m : A → ℝ) (hm : ∀ a, 0 ≤ m a)
    (sep : ∀ a a', m a≠0 → m a'≠0 → (∀ i ∈ is, read i (f a)=read i (f a')) → f a=f a') :
    potential (atSymbol f m) ≤ (is.map (fun i => potential (atSymbol (fun a => read i (f a)) m))).sum := by
  have back (b : B) (hb : atSymbol f m b≠0) : ∃ a, m a≠0 ∧ f a=b := by
    by_contra! h; apply hb; apply sum_eq_zero; intro a _
    by_cases eq : f a=b
    · have zero : m a=0 := by by_contra ne; exact h a ne eq
      simp [zero]
    · simp [eq]
  have s := separating read is (atSymbol f m) (symbol_nn f m hm) (fun b c hb hc same => by
    obtain ⟨a,ha,rfl⟩ := back b hb
    obtain ⟨a',ha',rfl⟩ := back c hc
    exact sep a a' ha ha' same)
  simpa only [composition] using s

lemma boolean (x : A → Bool) (m : A → ℝ) :
    potential (atSymbol x m)=bit (mass (part x false m)) (mass (part x true m)) := by
  have eq (b : Bool) : atSymbol x m b=mass (part x b m) := rfl
  unfold potential bit
  change xlog (∑ b, atSymbol x m b) - _ = _
  rw [Fintype.sum_bool,Fintype.sum_bool]
  simp only [eq,add_comm (mass (part x true m)) (mass (part x false m))]
  ring

theorem priced (x : A → Bool) (m : A → ℝ) (hm : ∀ a, 0 ≤ m a) (t : ℝ) :
    potential (atSymbol x m) ≤ mass m*exp (-t)+t*mass (part x true m) := by
  let z := exp (-t)
  have zp : 0 < z := exp_pos _
  have p : 0 < 1+z := by positivity
  have ref := bit_le_cross (mass_nonneg (part_nonneg x false hm)) (mass_nonneg (part_nonneg x true hm))
    (p := 1/(1+z)) (q := z/(1+z)) (by positivity) (by positivity)
    (by rw [← add_div,div_self p.ne'])
  rw [boolean]
  rw [one_div,log_inv,log_div zp.ne' p.ne',show log z = -t from log_exp _] at ref
  have lin := log_le_sub_one_of_pos p
  have tot : mass (part x false m)+mass (part x true m)=mass m := by
    rw [← mass_add,OrderedWindowEntropy.parts]
  have expensive : mass m*log (1+z) ≤ mass m*z := mul_le_mul_of_nonneg_left (by linarith only [lin]) (mass_nonneg hm)
  apply ref.trans
  change _ ≤ mass m*z+t*mass (part x true m)
  rw [← tot] at expensive ⊢; linarith only [expensive]

end EntropyObservations
