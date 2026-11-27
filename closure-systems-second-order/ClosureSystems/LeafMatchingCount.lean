import ClosureSystems.LinearLeafPivot

/-! A count of all matchings. Each conflict pivot costs one deletion on
a negative branch. Its positive branch also lowers a geometric size
budget by one level. Pascal's identity counts the possible positive steps. -/
open Finset LinearLeafPivot
open scoped Classical
namespace LeafMatchingCount
variable {E V : Type*} [DecidableEq E] [DecidableEq V]
variable (L : E → Finset V)

noncomputable def matchings (S : Finset E) : Finset (Finset E) :=
  S.powerset.filter (fun M => (M : Set E).Pairwise (fun e f => Disjoint (L e) (L f)))
def residual (S : Finset E) (e : E) : Finset E := (S.erase e).filter (fun f => Disjoint (L e) (L f))

lemma split (S : Finset E) (e : E) :
    #(matchings L S) ≤ #(matchings L (S.erase e)) + #(matchings L (residual L S e)) := by
  have sub : matchings L S ⊆ matchings L (S.erase e) ∪ (matchings L (residual L S e)).image (insert e) := by
    intro M hM
    obtain ⟨ms,pw⟩ := mem_filter.mp hM
    have incl := mem_powerset.mp ms
    by_cases em : e ∈ M
    · apply mem_union_right
      refine mem_image.mpr ⟨M.erase e, mem_filter.mpr ⟨mem_powerset.mpr ?_,pw.mono (by exact erase_subset ..)⟩,insert_erase em⟩
      intro f hf
      obtain ⟨fe, fm⟩ := mem_erase.mp hf
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨fe,incl fm⟩,pw em fm fe.symm⟩
    · apply mem_union_left
      exact mem_filter.mpr ⟨mem_powerset.mpr (fun f hf => mem_erase.mpr ⟨by rintro rfl; exact em hf,incl hf⟩),pw⟩
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

def initialSum (x j : ℕ) := ∑ i ∈ range (j+1), x.choose i

lemma positive (x j : ℕ) : 1 ≤ initialSum x j := by
  unfold initialSum
  simpa using (single_le_sum (f := fun i => x.choose i) (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.succ_pos j)))

lemma mono {x y : ℕ} (xy : x≤y) (j : ℕ) : initialSum x j ≤ initialSum y j :=
  sum_le_sum (fun _ _ => Nat.choose_le_choose _ xy)

lemma pascal (x j : ℕ) : initialSum (x+1) (j+1)=initialSum x (j+1)+initialSum x j := by
  unfold initialSum
  rw [sum_range_succ' _ (j+1)]
  simp only [Nat.choose_zero_right,Nat.choose_succ_succ,sum_add_distrib]
  rw [sum_range_succ' (fun i => x.choose i) (j+1)]
  simp only [Nat.choose_zero_right,Nat.succ_eq_add_one]
  omega

theorem bound (U : Finset E) (R : ℕ) (ρ : ℝ) (hρ : 0<ρ)
    (pivot : ∀ S ⊆ U, R < #S → ∃ e ∈ S, ρ*(#(residual L S e):ℝ) ≤ #S) :
    ∀ (S : Finset E), S ⊆ U → ∀ j : ℕ, (#S:ℝ)≤R*ρ^j →
      #(matchings L S) ≤ 2^R*initialSum #S j := by
  intro S
  induction S using Finset.strongInductionOn
  case _ S ih =>
    intro su j budget
    by_cases small : #S≤R
    · calc _ ≤ #S.powerset := card_filter_le ..
           _ = 2^#S := card_powerset _
           _ ≤ 2^R := Nat.pow_le_pow_right (by decide) small
           _ ≤ _ := Nat.le_mul_of_pos_right _ (positive _ _)
    have big : R < #S := by omega
    obtain ⟨e,he,shrink⟩ := pivot S su big
    cases j with
    | zero => simp only [pow_zero,mul_one] at budget; exact False.elim (small (by exact_mod_cast budget))
    | succ j =>
      have es := erase_ssubset he
      have rs : residual L S e ⊆ S.erase e := filter_subset .. 
      have re := rs.trans_ssubset es
      have c1 := card_le_card (erase_subset e S)
      have b1 : (#(S.erase e):ℝ)≤R*ρ^(j+1) := (by exact_mod_cast c1 : (#(S.erase e):ℝ)≤#S).trans budget
      have b2 : (#(residual L S e):ℝ)≤R*ρ^j := by
        apply le_of_mul_le_mul_left _ hρ
        apply shrink.trans (budget.trans_eq ?_)
        rw [pow_succ]; ring
      have n1 := ih _ es (es.subset.trans su) (j+1) b1
      have n2 := ih _ re (re.subset.trans su) j b2
      have cmp := mono (card_le_card rs) j
      have add := Nat.add_le_add n1 (n2.trans (Nat.mul_le_mul_left _ cmp))
      have cards : #(S.erase e)+1=#S := card_erase_add_one he
      apply (split L S e).trans (add.trans_eq ?_)
      rw [← Nat.mul_add,← pascal,cards]

end LeafMatchingCount
