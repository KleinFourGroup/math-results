import ClosureSystems.G2Product
import Mathlib.Analysis.SpecialFunctions.Log.Base
/-! Taking the logarithm of the actual lower-rank product cancels
each complete upper row, including the rank-zero factor of two. -/
open Finset Real G2Product
namespace LowerRankProduct

lemma product {n k : ℕ} (nk : 0<n) (kp : 0<k) :
    logb 2 (Davis.N n:ℝ) ≤ logb 2 (NK (Fin n) k:ℝ)+
      ∑ i∈range k,(logb 2 (Zlev (Fin n) i:ℝ)-(n.choose (i+1):ℝ)) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero kp.ne'
  let k := m+1
  have h := theoremR_upper (α:=Fin n) m
  simp only [Fintype.card_fin] at h
  change Davis.N n*2^(∑ i∈range k,n.choose i)*2^(n.choose k) ≤
    2*(∏ i∈range k,Zlev (Fin n) i)*NK (Fin n) k at h
  have z (i : ℕ) : 0<Zlev (Fin n) i := (Nat.two_pow_pos _).trans_le (zlev_lower n i nk)
  have np : 0<Davis.N n := Davis.one_le_N n
  have cp : 0<NK (Fin n) k := by
    by_contra! h0
    have zz : NK (Fin n) k=0 := by omega
    rw [zz,mul_zero] at h
    have h1 : 0<Davis.N n*2^(∑ i∈range k,n.choose i)*2^(n.choose k) := by positivity
    omega
  have rr : (0:ℝ)<Davis.N n := by exact_mod_cast np
  have rr' : (0:ℝ)<NK (Fin n) k := by exact_mod_cast cp
  have rz (i : ℕ) : (0:ℝ)<Zlev (Fin n) i := by exact_mod_cast z i
  have pp := prod_pos (s:=range k) (fun i _ => rz i)
  have hr : (Davis.N n:ℝ)*2^(∑ i∈range k,n.choose i)*2^(n.choose k) ≤
    2*(∏ i∈range k,(Zlev (Fin n) i:ℝ))*(NK (Fin n) k:ℝ) := by exact_mod_cast h
  have lg := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) hr
  rw [logb_mul (by positivity) (by positivity),logb_mul rr.ne' (by positivity),
    logb_mul (by positivity) rr'.ne',logb_mul (by norm_num) pp.ne',
    logb_prod _ _ (fun i _ => (rz i).ne')] at lg
  simp only [logb_pow,logb_self_eq_one (by norm_num : (1:ℝ)<2),mul_one,Nat.cast_sum] at lg
  have tel : (∑ i∈range k,n.choose i)+n.choose k=(∑ i∈range k,n.choose (i+1))+1 := by
    rw [←sum_range_succ,sum_range_succ']; simp
  have tr : (∑ i∈range k,(n.choose i:ℝ))+(n.choose k:ℝ)=(∑ i∈range k,(n.choose (i+1):ℝ))+1 := by exact_mod_cast tel
  change _ ≤ logb 2 (NK (Fin n) k:ℝ)+_
  rw [sum_sub_distrib]; linarith only [lg,tr]

lemma tail_cost (k v : ℕ) {e : ℝ} (ep : 0≤e) :
    (∑ i∈range k,if k ≤ i+v then e else 0) ≤ (v:ℝ)*e := by
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ ep
  have sub : (range k).filter (fun i => k ≤ i+v) ⊆ Ico (k-v) k := by
    intro i hi; obtain ⟨ri,iv⟩ := mem_filter.mp hi
    exact mem_Ico.mpr ⟨by omega,mem_range.mp ri⟩
  have h := card_le_card sub; rw [Nat.card_Ico] at h
  exact_mod_cast (show #((range k).filter (fun i => k ≤ i+v))≤v by omega)

end LowerRankProduct
