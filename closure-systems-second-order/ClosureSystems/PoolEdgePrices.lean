import ClosureSystems.PaperShortSum
import ClosureSystems.PaperGapBudget
import ClosureSystems.GapPriceConstants

/-! Uniform prices for the three retained edge lengths and each discarded
star. All longer violating sites at a given source share its distant-list
bound F. The coefficients are independent of F and the mark set. -/
open Finset ChainModel StoppedDyadCharge AcquiredPointLift ChangingWitnesses
open CleanupRequirements PaperShortSum PaperGapBudget
open scoped Classical
namespace PoolEdgePrices
variable {α : Type*} [Fintype α] [DecidableEq α]

noncomputable def unitFee (m L d : ℕ) : ℝ := (L:ℝ)^(d-1)/(m:ℝ)^d
noncomputable def nearFee (C : Family α) (name : Finset α → α) (marks : Finset α → Finset α)
    (m L : ℕ) (u : Finset α) := (#(centers name (marks u) u):ℝ)/m +
    ∑ q ∈ (plain C name (marks u) u).filter (fun q => #(q\u)≤3), unitFee m L #(q\u)

lemma edge {m k L a t : ℕ} (even : m=2*k) (hm : 1024 ≤ m) (sq : L^2 ≤ m) (hL : 1≤L)
    (ak : k≤a) (at' : a<t) (ht : t≤k+L) :
    1/((m-a).choose (t-a):ℝ) + 23552*(cap m a L 2 (min 4 (t-a)-1)/(1-(1/2:ℝ))) ≤
      (1000000000000:ℝ)*unitFee m L (min 4 (t-a)) := by
  let d := min 4 (t-a)
  have d0 : 1≤d := by unfold d; omega
  have d4 : d≤4 := min_le_left .. 
  have dj : d-1≤3 := by omega
  have de : 1+(d-1)=d := by omega
  have small : 32*L ≤ m := by
    by_cases h : 32≤L
    · nlinarith [Nat.mul_le_mul_right L h]
    · omega
  have sc := GapPriceConstants.short (j := d) even hm sq ht (by omega) d4
    (by dsimp [d]; omega : a+d≤t)
  have cc := GapPriceConstants.cleanup (a := a) (j := d-1) even hm sq (by omega) dj
  rw [de] at cc
  have fac : (d.factorial:ℝ)≤24 := by exact_mod_cast (Nat.factorial_le d4)
  have pw8 : (8:ℝ)^d≤8^4 := pow_le_pow_right₀ (by norm_num) d4
  have pw16 : (16:ℝ)^(d-1)≤16^3 := pow_le_pow_right₀ (by norm_num) dj
  have lp : (1:ℝ)≤(L:ℝ)^(d-1) := one_le_pow₀ (by exact_mod_cast hL)
  have mp : (0:ℝ)<(m:ℝ)^d := pow_pos (by exact_mod_cast (show 0 < m by omega)) _
  have s := mul_le_mul fac pw8 (by positivity) (by norm_num)
  have bds : (d.factorial:ℝ)*8^d ≤ 98304*(L:ℝ)^(d-1) := by norm_num at s; linarith
  have bdc : 512*(16:ℝ)^(d-1)*(L:ℝ)^(d-1) ≤ 2097152*(L:ℝ)^(d-1) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity); norm_num at pw16; linarith
  apply (add_le_add (sc.trans (div_le_div_of_nonneg_right bds mp.le))
    (mul_le_mul_of_nonneg_left (cc.trans (div_le_div_of_nonneg_right bdc mp.le)) (by norm_num))).trans
  change _ ≤ 1000000000000*((L:ℝ)^(d-1)/(m:ℝ)^d)
  rw [← mul_div_assoc,← mul_div_assoc,← add_div,div_le_div_iff_of_pos_right mp]
  nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) L) (d-1)]

theorem source (C : Family α) (name : Finset α → α) (marks : Finset α → Finset α) {k L F : ℕ}
    (even : Fintype.card α=2*k) (hm : 1024≤Fintype.card α) (sq : L^2≤Fintype.card α)
    (hL : 1≤L) (rk : ∀ q ∈ C, k≤#q ∧ #q≤k+L) (u : Finset α) (hu : u ∈ C)
    (far : #(PoolChain.midExc C (fun p => some (name p)) u)≤F) :
    shortPrice C name marks u + 23552*cleanPrice C name marks L u ≤
      1000000000000*(nearFee C name marks (Fintype.card α) L u + (F:ℝ)*unitFee (Fintype.card α) L 4) := by
  let m := Fintype.card α
  let E := plain C name (marks u) u
  have spec {q : Finset α} (h : q ∈ E) : q ∈ C ∧ u ⊂ q ∧ name u ∉ q :=
    mem_filter.mp (mem_filter.mp h).1
  let sh := fun q : Finset α => 1/((m-#u).choose (#q-#u):ℝ)
  let cl := fun q : Finset α => cap m #u L 2 (min 4 #(q\u)-1)/(1-(1/2:ℝ))
  have single (q : Finset α) (hq : q ∈ E) : sh q+23552*cl q ≤ 1000000000000*unitFee m L (min 4 #(q\u)) := by
    obtain ⟨mem,sub,_⟩ := spec hq
    unfold sh cl; rw [card_sdiff_of_subset sub.le]
    exact edge even hm sq hL (rk u hu).1 (card_lt_card sub) (rk q mem).2
  have whole := sum_le_sum single
  simp only [sum_add_distrib,← mul_sum] at whole
  let large := E.filter (fun q => ¬#(q\u)≤3)
  have nlarge : #large≤F := by
    apply le_trans (card_le_card (show large ⊆ PoolChain.midExc C (fun p => some (name p)) u from ?_)) far
    intro q h
    obtain ⟨mem,big⟩ := mem_filter.mp h
    obtain ⟨inC,sub,miss⟩ := spec mem
    rw [card_sdiff_of_subset sub.le] at big
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨inC,sub,fun y eq => (Option.some.inj eq) ▸ miss⟩,by omega⟩
  have parts := sum_filter_add_sum_filter_not E (fun q => #(q\u)≤3) (fun q => unitFee m L (min 4 #(q\u)))
  have high : (∑ q ∈ large, unitFee m L (min 4 #(q\u)))≤(F:ℝ)*unitFee m L 4 := by
    rw [sum_congr rfl (fun q h => congrArg (unitFee m L) (min_eq_left (by have := (mem_filter.mp h).2; omega))),
      sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast nlarge) (by unfold unitFee; positivity)
  have low : (∑ q ∈ E.filter (fun q => #(q\u)≤3), unitFee m L (min 4 #(q\u))) =
      ∑ q ∈ E.filter (fun q => #(q\u)≤3), unitFee m L #(q\u) :=
    sum_congr rfl (fun q h => congrArg (unitFee m L) (min_eq_right (by have := (mem_filter.mp h).2; omega)))
  rw [← parts,low] at whole
  have c := GapPriceConstants.cleanup (a := #u) (j := 0) even hm sq (rk u hu).2 (by decide)
  simp only [pow_zero,pow_one,mul_one,add_zero] at c
  have room := GapPriceConstants.room (a := #u) (j := 1) even hm sq (rk u hu).2 (by decide)
  have rm : m≤8*(m-#u) := by simpa [m] using room
  have mp : (0:ℝ)<(m:ℝ) := by exact_mod_cast (show 0 < m by dsimp [m]; omega)
  have den : (0:ℝ)<((m-#u:ℕ):ℝ) := by exact_mod_cast (show 0 < m-#u by omega)
  have bound : 3/((m-#u:ℕ):ℝ)≤24/(m:ℝ) := (div_le_div_iff₀ den mp).mpr (by exact_mod_cast (show 3*m≤24*(m-#u) by omega))
  change cap m #u L 2 0/(1-(1/2:ℝ)) ≤ 512/(m:ℝ) at c
  have star : 3/((m-#u:ℕ):ℝ)+23552*(cap m #u L 2 0/(1-(1/2:ℝ))) ≤ 1000000000000/(m:ℝ) := by
    have coef := add_le_add bound (mul_le_mul_of_nonneg_left c (show (0:ℝ)≤23552 by norm_num))
    apply coef.trans; rw [← mul_div_assoc,← add_div]; exact div_le_div_of_nonneg_right (by norm_num) mp.le
  have st := mul_le_mul_of_nonneg_left star (show 0≤(#(centers name (marks u) u):ℝ) by positivity)
  change (#(centers name (marks u) u):ℝ)*_+(∑ q ∈ E, sh q)+23552*((#(centers name (marks u) u):ℝ)*_+∑ q ∈ E, cl q) ≤
    1000000000000*((#(centers name (marks u) u):ℝ)/m+(∑ q ∈ E.filter (fun q => #(q\u)≤3), unitFee m L #(q\u))+
      (F:ℝ)*unitFee m L 4)
  dsimp only [large] at high
  dsimp only [m] at st whole high ⊢
  ring_nf at st whole high ⊢
  linarith only [st,whole,high]

end PoolEdgePrices
