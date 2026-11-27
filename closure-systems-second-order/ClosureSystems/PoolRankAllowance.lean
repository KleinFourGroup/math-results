import ClosureSystems.PoolDensityIdentity
import ClosureSystems.PaperShortSum

/-! Fix epsilon = 1/16. The complete deterministic short and long rank
allowances use at most one half of the exact binomial deficit, plus a
constant per visit divided by m. -/
open Finset ChainModel StoppedDyadCharge AcquiredPointLift ChangingWitnesses
open PropVDyadic PaperLongLevel PaperShortSum PoolDensityIdentity
open scoped Classical
namespace PoolRankAllowance
variable {α : Type*} [Fintype α] [DecidableEq α]

lemma by_rank (C : Family α) (f : ℕ → ℝ) {k H : ℕ} (hH : H≤Fintype.card α)
    (rk : ∀ u ∈ C, k≤#u ∧ #u≤H) :
    (∑ u ∈ C, site u*f #u) = ∑ a ∈ Icc k H, live C a*f a := by
  rw [← sum_fiberwise_of_maps_to (g := card) (t := Icc k H) (fun u hu => mem_Icc.mpr (rk u hu))]
  apply sum_congr rfl
  intro a ha
  unfold live
  rw [sum_sites (C.filter (fun u => #u=a)) a _ (fun τ h =>
    mem_filter.mpr ⟨h,card_pre τ ((mem_Icc.mp ha).2.trans hH)⟩),sum_mul]
  apply sum_congr rfl
  intro u hu
  obtain ⟨hc,hs⟩ := mem_filter.mp hu
  unfold site
  rw [hs]
  congr 1
  exact count_congr _ _ (fun τ => ⟨fun h => ⟨h,h ▸ hc⟩,And.left⟩)

lemma numeric {m k L w a : ℕ} (even : m=2*k) (hm : 1024 ≤ m)
    (sq : L^2 ≤ m) (lo : k≤a) (hi : a≤k+L) :
    ((ell k (8*w) a:ℕ):ℝ)/((m-a:ℕ):ℝ) + rankFee m k a (1/16) ≤
      (32*(w:ℝ)+18432)/(m:ℝ) + (1/4:ℝ)*(((a-k:ℕ):ℝ)^2/(m:ℝ)) := by
  have small : 32*L ≤ m := by
    by_cases h : 32≤L
    · nlinarith [Nat.mul_le_mul_right L h]
    · omega
  have mp : (0:ℝ)<(m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have kp : (0:ℝ)<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have den : (m:ℝ)≤4*((m-a:ℕ):ℝ) := by exact_mod_cast (show m≤4*(m-a) by omega)
  have pos : (0:ℝ)<((m-a:ℕ):ℝ) := by linarith
  let h : ℝ := ((a-k:ℕ):ℝ)
  have ellR : (ell k (8*w) a:ℝ) ≤ 8*(w:ℝ)+16*h := by
    dsimp [h]
    exact_mod_cast (show ell k (8*w) a ≤ 8*w+16*(a-k) by unfold ell; omega)
  have inv : (1:ℝ)/((m-a:ℕ):ℝ) ≤ 4/(m:ℝ) := (div_le_div_iff₀ pos mp).mpr (by linarith)
  have ellfee := mul_le_mul ellR inv (by positivity) (show 0 ≤ 8*(w:ℝ)+16*h by dsimp [h]; positivity)
  have kR : (m:ℝ)=2*k := by exact_mod_cast even
  have rank : rankFee m k a (1/16) = (32*h+h^2/8)/(m:ℝ) := by
    unfold rankFee h; rw [kR]; field_simp; ring
  rw [rank]
  have young : 96*h ≤ h^2/8+18432 := by nlinarith [sq_nonneg (h-384)]
  rw [← div_eq_mul_one_div] at ellfee
  calc
    _ ≤ (8*(w:ℝ)+16*h)*(4/(m:ℝ))+(32*h+h^2/8)/(m:ℝ) := add_le_add ellfee le_rfl
    _ = (32*(w:ℝ)+96*h+h^2/8)/(m:ℝ) := by ring
    _ ≤ (32*(w:ℝ)+18432+h^2/4)/(m:ℝ) := div_le_div_of_nonneg_right (by linarith) mp.le
    _ = _ := by unfold h; ring

theorem allowance (C : Family α) {k L w : ℕ} (even : Fintype.card α=2*k)
    (hm : 1024≤Fintype.card α) (sq : L^2≤Fintype.card α)
    (rk : ∀ u ∈ C, k≤#u ∧ #u≤k+L) (ret : Returns C 0 (k+L) (1/2)) :
    (∑ u ∈ C, site u*(((ell k (8*w) #u:ℕ):ℝ)/((Fintype.card α-#u:ℕ):ℝ))) +
      (∑ t ∈ Icc k (k+L), rankFee (Fintype.card α) k t (1/16)*live C t) ≤
      2*((32*(w:ℝ)+18432)/(Fintype.card α:ℝ))*((Fintype.card α).factorial:ℝ) +
      (1/2:ℝ)*deficit C k (k+L) := by
  have small : 2*L≤Fintype.card α := by
    by_cases h : 2≤L
    · nlinarith [Nat.mul_le_mul_right L h]
    · omega
  have ground : k+L≤Fintype.card α := by omega
  have mass := VarianceSourceSum.site_mass C ground (fun u hu => (rk u hu).2) (by norm_num : (1/2:ℝ)<1) ret
  have teq := by_rank C (fun _ => 1) ground rk
  simp only [mul_one] at teq
  change (∑ u ∈ C, site u) ≤ _ at mass
  rw [teq] at mass
  have v0 (a : ℕ) : 0≤live C a := by unfold live count; positivity
  have dl := BinomRatio.delta_link (show 1≤k by omega) (H := k+L) (by omega) (live C) v0 (fun t ht => by
    have := (mem_Icc.mp ht).2
    exact (Nat.pow_le_pow_left (show t-k≤L by omega) 2).trans (even ▸ sq))
  rw [← even] at dl
  change _ ≤ 2*deficit C k (k+L) at dl
  have per := sum_le_sum (s := Icc k (k+L)) (fun a ha =>
    mul_le_mul_of_nonneg_left (numeric (w := w) even hm sq (mem_Icc.mp ha).1 (mem_Icc.mp ha).2) (v0 a))
  simp only [mul_add,sum_add_distrib] at per
  rw [← sum_mul] at per
  have fix (a : ℕ) : live C a*((1/4:ℝ)*(((a-k:ℕ):ℝ)^2/(Fintype.card α:ℝ))) =
    (1/4:ℝ)*(live C a*(((a-k:ℕ):ℝ)^2/(Fintype.card α:ℝ))) := by ring
  simp_rw [fix] at per
  rw [← mul_sum] at per
  rw [by_rank C (fun a => ((ell k (8*w) a:ℕ):ℝ)/((Fintype.card α-a:ℕ):ℝ)) ground rk]
  conv_lhs => rhs; arg 2; ext a; rw [mul_comm]
  apply per.trans
  have fee := mul_le_mul_of_nonneg_right mass (show 0≤(32*(w:ℝ)+18432)/(Fintype.card α:ℝ) by positivity)
  norm_num at fee
  nlinarith only [dl,fee]

end PoolRankAllowance
