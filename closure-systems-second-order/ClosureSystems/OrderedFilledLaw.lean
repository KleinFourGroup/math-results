import ClosureSystems.FilledEntropy
import ClosureSystems.OrderedWindowEntropy

/-! Exact entropy, on the same finite masses and the same complete pool
order as used by the weighted row bounds. Outside the fill support the
law is zero, which also covers the empty candidate pool. -/
open Finset SplitEntropy FarStarEntropy OrderedWindowEntropy ForcedFibres BlockIndependent Real
open scoped Classical
namespace OrderedFilledLaw
variable {A I α : Type} [Fintype A] [Fintype α] [DecidableEq α]

theorem recover (x : I → A → Bool) (is : List I) (m : A → ℝ)
    (separate : ∀ a b, m a ≠ 0 → m b ≠ 0 → (∀ i∈is, x i a=x i b) → a=b) :
    ordered x (fun _ => 1) is m=potential m := by
  classical
  induction is generalizing m with
  | nil =>
    by_cases exists_pos : ∃ a, m a≠0
    · obtain ⟨a,ha⟩ := exists_pos
      have zero (i : A) (h : i≠a) : m i=0 := by
        by_contra hi; exact h (separate i a hi ha (by simp))
      have h1 : mass m=m a := by unfold mass; apply sum_eq_single a <;> simp_all
      have h2 : (∑ i, xlog (m i))=xlog (m a) := by apply sum_eq_single a <;> simp_all
      simp [ordered,potential,h1,h2]
    · push_neg at exists_pos; simp [ordered,potential,mass,exists_pos]
  | cons i is ih =>
    have recur (b : Bool) := ih (part (x i) b m) (by
      intro a c ha hc eq
      have branch (u : A) (hu : part (x i) b m u≠0) : x i u=b ∧ m u≠0 := by
        by_cases h : x i u=b <;> simp_all [part]
      obtain ⟨ba,ma⟩ := branch a ha; obtain ⟨bc,mc⟩ := branch c hc
      apply separate a c ma mc; intro j hj; rcases List.mem_cons.mp hj with rfl|h
      · exact ba.trans bc.symm
      · exact eq _ h)
    have h := potential_split (part (x i) false m) (part (x i) true m)
    have localZero (a : A) : bit (part (x i) false m a) (part (x i) true m a)=0 := by
      cases hh : x i a <;> simp [part,hh]
    rw [parts] at h
    simp only [localZero,sum_const_zero,sub_zero] at h
    simp only [ordered,one_mul,recur]; linarith only [h]

noncomputable def law (C : Family α) (G : Finset (Family α)) (T : Family α) :=
  if T∈outputs C G then filledMass C G T else 0

lemma nonneg (C : Family α) (G : Finset (Family α)) (T : Family α) : 0≤law C G T := by
  unfold law filledMass; split <;> positivity
lemma support (C : Family α) (G : Finset (Family α)) (T : Family α) (h : law C G T≠0) : T⊆C := by
  unfold law at h; split at h
  next hit => exact mem_powerset.mp (mem_filter.mp hit).1
  next => contradiction

lemma integrate (C : Family α) (G : Finset (Family α)) (f : Family α → ℝ) :
    (∑ T,law C G T*f T)=∑ T∈outputs C G, filledMass C G T*f T := by
  simp only [law,ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter]

theorem mass_one (C : Family α) (G : Finset (Family α)) (ne : G.Nonempty) (ok : ∀ a∈G,IntInd a ∧ a⊆C) :
    mass (law C G)=1 := by simpa [mass] using (integrate C G (fun _ => 1)).trans (by simpa using total_mass C G ne ok)

theorem exact_order (C : Family α) (G : Finset (Family α)) (ne : G.Nonempty) (ok : ∀ a∈G,IntInd a ∧ a⊆C)
    (is : List (Finset α)) (allSites : is.toFinset=C) :
    ordered (fun q (T : Family α) => decide (q∈T)) (fun _ => 1) is (law C G)/log 2 =
      logb 2 (#G:ℝ)+(∑ T,law C G T*(#(forcedSites C (irr T)):ℝ)) := by
  rw [recover]
  · rw [potential,mass_one C G ne ok]
    have orig := filled_entropy C G ne ok
    rw [integrate,pushforward C G ok (fun A => (#(forcedSites C A):ℝ))]
    have form : (∑ T,xlog (law C G T))=∑ T∈outputs C G, xlog (filledMass C G T) := by
      simp only [law,apply_ite xlog,xlog_zero,← sum_filter,filter_mem_eq_inter,univ_inter]
    rw [form]; simp only [xlog,log_one,mul_zero,zero_sub,neg_div,Finset.sum_div,mul_div_assoc]
    simpa only [Finset.sum_div,Real.logb] using orig
  · intro T S hT hS eq
    ext q; by_cases qc : q∈C
    · have hh := eq q (List.mem_toFinset.mp (allSites ▸ qc))
      simpa only [decide_eq_decide] using hh
    · have nt : q∉T := fun h => qc (support C G _ hT h)
      have ns : q∉S := fun h => qc (support C G _ hS h)
      simp [nt,ns]

end OrderedFilledLaw
