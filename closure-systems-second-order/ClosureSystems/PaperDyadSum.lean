import ClosureSystems.SingletonCredits

/-! Exact partition of the paper band and the sum of the genuine
singleton empty-past term. It costs at most 8/w times the global miss
probability when the initial dyadic scale is 8w. -/
open Finset ChainModel StoppedDyadCharge AcquiredPointLift ChangingWitnesses
open PropVDyadic PaperVarianceBand SingletonCredits
open scoped Classical
namespace PaperDyadSum

def times (k w L : ℕ) := Icc (k+8*w) (k+L)
def row (k w L i : ℕ) := Icc (T₁ k w i) (T₂ k (k+L) w i)

lemma partition {k w L : ℕ} (hw : 1≤w) :
    (Dy k (k+L) w).biUnion (row k w L)=times k w L := by
  ext t
  constructor
  · intro h
    obtain ⟨i,_,h⟩ := mem_biUnion.mp h
    obtain ⟨low,hi⟩ := mem_Icc.mp h
    have first : w ≤ 2^i*w := by simpa using Nat.mul_le_mul_right w (Nat.one_le_two_pow (n := i))
    unfold T₁ at low
    exact mem_Icc.mpr ⟨by omega,hi.trans (min_le_right ..)⟩
  · intro h
    obtain ⟨low,hi⟩ := mem_Icc.mp h
    have spec := kOf_spec (lo := k) (t := t) (by omega : 0<8*w) (by omega)
    let i := kOf k (8*w) t
    have idx : i ≤ Nat.log 2 (((k+L)-k)/(8*w)) :=
      Nat.log_mono_right (Nat.div_le_div_right (Nat.sub_le_sub_right hi _))
    have e₁ : 2^i*(8*w)=8*(2^i*w) := by ring
    have e₂ : 2^(i+1)*(8*w)=16*(2^i*w) := by ring
    change 2^i*(8*w) ≤ t-k ∧ t-k < 2^(i+1)*(8*w) at spec
    exact mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),mem_Icc.mpr ⟨by unfold T₁; omega,
      le_min (by omega) hi⟩⟩

lemma sum_eq {k w L : ℕ} (hw : 1≤w) (f : ℕ → ℝ) :
    (∑ i ∈ Dy k (k+L) w, ∑ t ∈ row k w L i, f t) = ∑ t ∈ times k w L, f t := by
  have hd : ((Dy k (k+L) w : Finset ℕ) : Set ℕ).PairwiseDisjoint (row k w L) :=
    PropVDyadic.disjoint hw
  rw [← sum_biUnion hd,partition hw]

lemma in_row {k w L i t : ℕ} (hw : 1≤w) (ht : t ∈ row k w L i) :
    scale k w t=8*Sk w i ∧ pivot k w t=Bk k w i ∧
    k+scale k w t/8=A₀ k w i := by
  have eq := zf_on_dyad hw ht
  change scale k w t=8*Sk w i at eq
  refine ⟨eq,?_,?_⟩
  · unfold pivot; rw [eq]; unfold Bk Sk; omega
  · rw [eq]; unfold A₀ Sk; omega

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem empty_sum (C : Family α) (lab : Finset α → Option α) (x : Finset α → α)
    (hx : ∀ v, #(PivotPool.W C lab v)=1 → PivotPool.W C lab v={x v})
    {k w L : ℕ} (even : Fintype.card α=2*k) (hm : 1024 ≤ Fintype.card α)
    (hsq : L^2 ≤ Fintype.card α) (hw : 4≤w) (hL : 8*w ≤ L)
    (ret : Returns C 0 (k+L) (1/2)) :
    (∑ t ∈ times k w L, (Fintype.card α:ℝ)/(scale k w t:ℝ)^2 *
      total C lab x (pivot k w t) (k+L) t (PsiSplit.hP C (pivot k w t))) ≤
      (8/(w:ℝ))*count (fun τ => GoodPivotCredit.emptyPast C (k+L) (pre τ)) := by
  let M := count (fun τ => GoodPivotCredit.emptyPast C (k+L) (pre τ))
  have m0 : 0≤M := by unfold M count; positivity
  have w1 : 1≤w := by omega
  have lsmall : 32*L ≤ Fintype.card α := by
    by_cases h : 32≤L
    · nlinarith [Nat.mul_le_mul_right L h]
    · omega
  have per (i : ℕ) (hi : i ∈ Dy k (k+L) w) :
      (∑ t ∈ row k w L i, (Fintype.card α:ℝ)/(scale k w t:ℝ)^2 *
        total C lab x (pivot k w t) (k+L) t (PsiSplit.hP C (pivot k w t))) ≤
        (4*M)*(1/(Sk w i:ℝ)) := by
    have geo := dyad_ok (lo := k) (H := k+L) (m := Fintype.card α) (G := 0) (Ex := 0) w1
      (by omega : 8*w ≤ k+L-k) (by omega) (by omega) (by omega) hi
    obtain ⟨blo,lr,top,_,spos,_⟩ := geo
    have len : T₂ k (k+L) w i - Bk k w i ≤ 2*(8*Sk w i) := by
      have h := min_le_left (k+16*(2^i*w)-1) (k+L)
      unfold T₂ Bk Sk; omega
    have bd := good_dyad C lab x hx (b := Bk k w i) (z := 8*Sk w i) (by omega) blo lr top (by omega)
      len (by norm_num : (1/2:ℝ)<1) ret
    have eq (t : ℕ) (ht : t ∈ row k w L i) := in_row w1 ht
    change _ ≤ _ at bd
    calc
      _ = ∑ t ∈ row k w L i, (Fintype.card α:ℝ)/((8*Sk w i:ℕ):ℝ)^2 *
          total C lab x (Bk k w i) (k+L) t (PsiSplit.hP C (Bk k w i)) :=
        sum_congr rfl (fun t h => by rw [(eq t h).1,(eq t h).2.1])
      _ ≤ _ := bd
      _ ≤ _ := by
        have dn : (0:ℝ)<((Fintype.card α-Bk k w i:ℕ):ℝ) := by exact_mod_cast (show 0<Fintype.card α-Bk k w i by omega)
        have ratio : (Fintype.card α:ℝ) ≤ 4*((Fintype.card α-Bk k w i:ℕ):ℝ) := by
          exact_mod_cast (show Fintype.card α ≤ 4*(Fintype.card α-Bk k w i) by omega)
        have sp : (0:ℝ)<(Sk w i:ℝ) := by exact_mod_cast spos
        change _*M ≤ _
        calc
          _ ≤ (4/(Sk w i:ℝ))*M := by
            apply mul_le_mul_of_nonneg_right _ m0
            push_cast; field_simp; nlinarith
          _ = _ := by ring
  rw [← sum_eq w1]
  apply (sum_le_sum per).trans
  rw [← mul_sum]
  calc
    _ ≤ 4*M*(2/(w:ℝ)) := mul_le_mul_of_nonneg_left (sum_inv_Sk w1) (by positivity)
    _ = _ := by ring

end PaperDyadSum
