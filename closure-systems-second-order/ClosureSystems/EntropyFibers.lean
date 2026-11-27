import ClosureSystems.ConditionalRowCharge
import ClosureSystems.PredictiveMaskEntropy

/-! Exact finite entropy disintegration, subadditivity for a separating list
of observations and entropy bounds on a restricted support. All measures can
have arbitrary nonnegative total mass, including zero. -/
open Finset Real FarStarEntropy ConditionalRowCharge SplitEntropy
open scoped Classical
namespace EntropyFibers
variable {A S T : Type*} [Fintype A] [Fintype S] [Fintype T]

theorem chain (f : A → S) (m : A → ℝ) :
    potential m = potential (atSymbol f m) + ∑ s, potential (fiber f s m) := by
  simp only [potential,mass_symbol,fiber_mass,sum_sub_distrib]
  have single (a : A) : (∑ s, xlog (fiber f s m a))=xlog (m a) := by
    simp only [fiber,apply_ite xlog,xlog_zero]
    simp
  rw [sum_comm (f := fun s a => xlog (fiber f s m a))]
  simp_rw [single]
  ring

lemma symbol_nn (f : A → S) (m : A → ℝ) (hm : ∀ a, 0 ≤ m a) (s : S) :
    0 ≤ atSymbol f m s := sum_nonneg (fun a _ => by split <;> simp_all)

theorem superadd (m n : A → ℝ) (hm : ∀ a, 0 ≤ m a) (hn : ∀ a, 0 ≤ n a) :
    potential m+potential n ≤ potential (m+n) := by
  linarith only [potential_split m n,grouped_bit m n hm hn]

theorem superSum (U : Finset S) (m : S → A → ℝ) (hm : ∀ s a, 0 ≤ m s a) :
    ∑ s ∈ U, potential (m s) ≤ potential (fun a => ∑ s ∈ U, m s a) := by
  induction U using Finset.induction_on with
  | empty => simp [potential,mass]
  | insert s U hs ih =>
    simp only [sum_insert hs]
    exact (add_le_add_right ih _).trans (superadd (m s) (fun a => ∑ t ∈ U, m t a) (hm s)
      (fun a => sum_nonneg (fun t _ => hm t a)))

lemma fiber_nn (f : A → S) (s : S) (m : A → ℝ) (hm : ∀ a, 0 ≤ m a) :
    ∀ a, 0 ≤ fiber f s m a := fun a => by unfold fiber; split <;> simp_all

theorem conditional_le (f : A → S) (g : A → T) (m : A → ℝ) (hm : ∀ a, 0 ≤ m a) :
    ∑ s, potential (atSymbol g (fiber f s m)) ≤ potential (atSymbol g m) := by
  have h := superSum univ (fun s => atSymbol g (fiber f s m))
    (fun s => symbol_nn g _ (fiber_nn f s m hm))
  apply h.trans_eq
  congr 1; funext t
  simp only [atSymbol,fiber]
  rw [sum_comm]
  apply sum_congr rfl; intro a _
  by_cases eq : g a=t <;> simp [eq]

theorem support_card (u : Finset A) (m : A → ℝ) (hm : ∀ a, 0 ≤ m a)
    (supp : ∀ a, a ∉ u → m a=0) : potential m ≤ mass m*log (#u:ℝ) := by
  have mass_eq : mass (fun a : u => m a)=mass m := by
    unfold mass; rw [sum_coe_sort]
    exact sum_subset (subset_univ u) (fun a _ ha => supp a ha)
  have sx : (∑ a : u, xlog (m a))=∑ a, xlog (m a) := by
    rw [sum_coe_sort u (fun a => xlog (m a))]; exact sum_subset (subset_univ u) (fun a _ ha => by simp [supp a ha])
  rcases u.eq_empty_or_nonempty with he|hp
  · subst u; have zero : ∀ a, m a=0 := fun a => supp a (notMem_empty a)
    simp [potential,mass,zero]
  · letI := hp.to_subtype
    have h := potential_le_log_card (x := fun a : u => m a) (fun a => hm a)
    simpa only [potential,mass_eq,sx,Fintype.card_coe] using h

theorem separating {I : Type*} {Y : I → Type*} [∀ i, Fintype (Y i)]
    (read : (i : I) → A → Y i) (is : List I) (m : A → ℝ) (hm : ∀ a, 0 ≤ m a)
    (sep : ∀ a b, m a≠0 → m b≠0 → (∀ i ∈ is, read i a=read i b) → a=b) :
    potential m ≤ (is.map (fun i => potential (atSymbol (read i) m))).sum := by
  induction is generalizing m with
  | nil =>
    simp only [List.map_nil,List.sum_nil]
    by_cases ex : ∃ a, m a≠0
    · obtain ⟨a,ha⟩ := ex
      have h := support_card {a} m hm (fun b hb => by
        by_contra non
        exact hb (mem_singleton.mpr (sep b a non ha (by simp))))
      simpa using h
    · have h : ∀ a, m a=0 := by simpa using ex
      simp [potential,mass,h]
  | cons i is ih =>
    let f := read i
    have sub (s : Y i) : potential (fiber f s m) ≤
        (is.map (fun j => potential (atSymbol (read j) (fiber f s m)))).sum := by
      apply ih _ (fiber_nn f s m hm)
      intro a b ha hb same
      have ea : f a=s ∧ m a≠0 := by simpa [fiber] using ha
      have eb : f b=s ∧ m b≠0 := by simpa [fiber] using hb
      exact sep a b ea.2 eb.2 (fun j hj => by
        rcases List.mem_cons.mp hj with eq|h
        · subst j; exact ea.1.trans eb.1.symm
        · exact same j h)
    have marg (ls : List I) :
        (∑ s, (ls.map (fun j => potential (atSymbol (read j) (fiber f s m)))).sum) ≤
        (ls.map (fun j => potential (atSymbol (read j) m))).sum := by
      induction ls with
      | nil => simp
      | cons j ls jh =>
        simp only [List.map_cons,List.sum_cons,sum_add_distrib]
        exact add_le_add (conditional_le f (read j) m hm) jh
    rw [chain f m,List.map_cons,List.sum_cons]
    exact add_le_add_right ((sum_le_sum (fun s _ => sub s)).trans (marg is)) _

end EntropyFibers
