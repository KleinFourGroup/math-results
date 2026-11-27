import ClosureSystems.DisplacedUpperTail
/-! All high ranks of a completed even cube. At r=k+floor(sqrt n)
the remaining partition projects to the middle of a strictly smaller
even cube and uses at most three quarters of the induction allowance. -/
open Finset Real G2Product BlockFactor DisplacedUpperTail
open scoped Classical
namespace SharpUpperHalf
set_option maxRecDepth 4500
noncomputable def constant : ℝ := max (4*|SharpSquareRootBlock.constant|)
  ((SharpSquareRootBlock.start:ℝ)*2^SharpSquareRootBlock.start)
lemma nonneg : 0≤constant := (mul_nonneg (by norm_num) (abs_nonneg _)).trans (le_max_left ..)

theorem completed {n k : ℕ} (ev : n=2*k) (np : 0<n) (α : Type) [Fintype α] [DecidableEq α]
    (ground : Fintype.card α=n) :
    logb 2 (NK α k:ℝ) ≤ (n.choose k:ℝ)*(1+constant/n) := by
  induction n using Nat.strong_induction_on generalizing k α with
  | h n ih =>
    let K : ℝ := n.choose k
    have nk : k≤n := by omega
    have kp : 0<k := by omega
    have kg : (1:ℝ)≤K := by dsimp [K]; exact_mod_cast (show 1≤n.choose k from Nat.choose_pos nk)
    have nr : (0:ℝ)<n := by exact_mod_cast np
    by_cases big : SharpSquareRootBlock.start≤n
    · let L := n.sqrt
      have sq : L^2≤n := by simpa [L,pow_two] using Nat.sqrt_le n
      have up : n<(L+1)^2 := by simpa [L,pow_two] using Nat.lt_succ_sqrt n
      have b0 := (le_max_right _ _).trans big
      change (8*262144+1024)^2≤n at b0
      have nb : 1024≤n := by omega
      have bound : 32*L≤n := by
        by_cases h : L≤32
        · omega
        · exact (Nat.mul_le_mul_right L (by omega : 32≤L)).trans (by simpa [pow_two] using sq)
      have lp : 0<L := by by_contra! h; have z : L=0 := Nat.eq_zero_of_le_zero h; rw [z] at up; norm_num at up; omega
      let c := k-L
      have cp : 0<c := by dsimp [c]; omega
      have sp : 0<2*c := by omega
      have small : 2*c<n := by dsimp [c]; omega
      have centered (β : Type) [Fintype β] [DecidableEq β] (eq : Fintype.card β=2*c) :
          logb 2 (NK β c:ℝ) ≤ ((2*c).choose c:ℝ)*(1+constant/(2*c:ℕ)) :=
        ih (2*c) small rfl sp β eq
      have displaced := DisplacedUpperTail.shift (α:=α) (r:=k+L) centered (by dsimp [c]; omega) (by dsimp [c]; omega)
      have gn : k+L+c=n := by dsimp [c]; omega
      rw [gn,log_NK (k+L) (by omega),ground] at displaced
      have factor := block_factor_upper (α:=α) k L lp
      have product := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (om_pos k) factor
      rw [logb_mul (SharpSquareRootBlock.ob_pos k L).ne' (om_pos (k+L)).ne'] at product
      have root := SharpSquareRootBlock.square_root ground ev big
      have step := contraction ev sq up nb
      have sn : (0:ℝ)<(2*c:ℕ) := by exact_mod_cast sp
      have ratio : (n.choose (k+L):ℝ)/(2*c:ℕ) ≤ (3/4:ℝ)*K/n :=
        (div_le_div_iff₀ sn nr).mpr step
      have p := mul_le_mul_of_nonneg_left ratio nonneg
      have cap : 4*SharpSquareRootBlock.constant≤constant :=
        (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)).trans (le_max_left ..)
      have cap' := mul_le_mul_of_nonneg_right cap (show 0≤K/n by positivity)
      rw [log_NK k kp,ground]
      change K+logb 2 (Om α k) ≤ K*(1+constant/n)
      change logb 2 (Ob α k L) ≤ SharpSquareRootBlock.constant*K/n at root
      simp only [div_eq_mul_inv] at p cap' root displaced ⊢
      linarith only [p,cap',root,displaced,product]
    · have t : n≤SharpSquareRootBlock.start := le_of_lt (lt_of_not_ge big)
      have cnt : NK α k ≤ 2^(2^n) := by
        apply (card_le_univ _).trans; simp [Fintype.card_finset,ground]
      have pos : (0:ℝ)<NK α k := by exact_mod_cast card_pos.mpr (show (PositiveSliceProjection.families α k).Nonempty from ⟨_,PositiveSliceProjection.full_mem k⟩)
      have le := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) pos (show (NK α k:ℝ)≤(2:ℝ)^(2^n:ℕ) by exact_mod_cast cnt)
      rw [logb_pow,logb_self_eq_one (by norm_num),mul_one] at le
      have a : (n:ℝ)≤SharpSquareRootBlock.start := by exact_mod_cast t
      have b : (2:ℝ)^n ≤ 2^SharpSquareRootBlock.start := pow_le_pow_right₀ (by norm_num) t
      have f := (mul_le_mul a b (by positivity) (by positivity)).trans (le_max_right (4*|SharpSquareRootBlock.constant|) _)
      change (n:ℝ)*2^n≤constant at f
      have frac : (2:ℝ)^n ≤ constant/n := (le_div_iff₀ nr).mpr (by linarith only [f])
      have one := mul_le_mul_of_nonneg_right kg (div_nonneg nonneg nr.le)
      push_cast at le
      change _ ≤ K*(1+constant/n)
      linarith only [kg,one,le,frac]

theorem partition {n k : ℕ} (ev : n=2*k) (np : 0<n) (α : Type) [Fintype α] [DecidableEq α]
    (ground : Fintype.card α=n) : logb 2 (Om α k) ≤ constant*(n.choose k:ℝ)/n := by
  have h := completed ev np α ground
  rw [log_NK k (by omega),ground] at h; simp only [div_eq_mul_inv] at h ⊢; linarith only [h]

end SharpUpperHalf
