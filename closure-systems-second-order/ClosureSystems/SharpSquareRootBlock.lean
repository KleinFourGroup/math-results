import ClosureSystems.CoarseBandSetup
/-! The agenda target, for the project's true weighted block sum Ob.
For every sufficiently large even ground set its square-root block
has base-two logarithm at most an absolute constant times K/n. -/
open Finset Real BlockFactor BlockIndependent G2Product CoarseBandSetup
open TerminalFlowCaps TerminalWindowArithmetic PolynomialWindowScales
open scoped Classical
namespace SharpSquareRootBlock
variable {α : Type} [Fintype α] [DecidableEq α]
noncomputable def constant : ℝ := TerminalPoolCount.constant+10000/log 2
noncomputable def start : ℕ := max ((threshold B)^100) ((8*262144+1024)^2)

lemma taxes {n L : ℕ} {K : ℝ} (hk : 0≤K) (big : 1024≤n) (large : (threshold B)^100≤n)
    (sq : L^2≤n) (len : 1≤L) :
    tax n (degree n) (4*K) (4*K)+tax n (degree n) (4*K) (16*K)+
      tax n (n^2/256) (((L:ℝ)+1)*K) (((L:ℝ)+1)*K) ≤ 10000*K/n := by
  let z := root n
  let D := n^2/256
  have x := bounds B n large
  have zr1 : 1 ≤ (z:ℝ) := by exact_mod_cast x.zlo.trans' (by decide : 1≤2)
  have nr : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have nr1 : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have dp : 0<D := Nat.div_pos (by nlinarith [big]) (by decide)
  have dd : (0:ℝ)<D := by exact_mod_cast dp
  have dl : n^2≤512*D := by dsimp [D]; omega
  have dr : (n:ℝ)^2≤512*(D:ℝ) := by exact_mod_cast dl
  have degEq : (degree n:ℝ)=(n:ℝ)*(z:ℝ)^20 := by simp [degree,z]
  have zp : (z:ℝ) ≤ (z:ℝ)^20 := by simpa using (pow_le_pow_right₀ zr1 (by decide : 1≤20))
  have fine : 3*log (n:ℝ)/(degree n:ℝ) ≤ 303/(n:ℝ) := by
    rw [degEq,div_le_div_iff₀ (by positivity) nr]; nlinarith only
      [mul_le_mul_of_nonneg_right x.logs nr.le,mul_le_mul_of_nonneg_right zp nr.le]
  have tiny : 1/(n:ℝ)^2 ≤ 1/(n:ℝ) := by apply one_div_le_one_div_of_le nr; nlinarith
  have lenR : (L:ℝ)≤n := by exact_mod_cast (show L≤n by nlinarith)
  have lx := (scale (F:=degree n) large sq le_rfl).2.2.2.1
  have ln : log (n:ℝ) ≤ logb 2 ((n:ℝ)+1) := by
    rw [logb,le_div_iff₀ (by positivity)]
    have mono := log_le_log nr (show (n:ℝ)≤n+1 by linarith)
    have lg := log_nonneg nr1
    nlinarith only [mono,mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le lg,lg]
  have ll : (L:ℝ)*log (n:ℝ)≤n := (mul_le_mul_of_nonneg_left ln (Nat.cast_nonneg L)).trans lx
  have p : log (n:ℝ)≤n := (Real.log_le_sub_one_of_pos nr).trans (by linarith)
  have sumln : ((L:ℝ)+1)*log (n:ℝ)≤2*(n:ℝ) := by linarith
  have coarse : 3*log (n:ℝ)/(D:ℝ)*((L:ℝ)+1) ≤ 3072/(n:ℝ) := by
    rw [div_mul_eq_mul_div,div_le_div_iff₀ dd nr]
    nlinarith only [mul_le_mul_of_nonneg_right sumln nr.le,dr]
  have tiny2 : 1/(n:ℝ)^2*((L:ℝ)+1) ≤ 2/(n:ℝ) := by
    have rr : (n:ℝ)^2≠0 := by positivity
    field_simp; nlinarith only [lenR,nr1]
  unfold tax; change _ + (1/(n:ℝ)^2*(((L:ℝ)+1)*K)+(3*log (n:ℝ)/D)*(((L:ℝ)+1)*K)) ≤ _
  have a := mul_le_mul_of_nonneg_right tiny hk
  have b := mul_le_mul_of_nonneg_right fine hk
  have c := mul_le_mul_of_nonneg_right coarse hk
  have d := mul_le_mul_of_nonneg_right tiny2 hk
  have pos : 0≤K/(n:ℝ) := by positivity
  simp only [div_eq_mul_inv] at a b c d pos ⊢
  linarith only [a,b,c,d,pos]

lemma ob_pos (k L : ℕ) : 0<Ob α k L := by
  unfold Ob; apply sum_pos'; · exact fun V _ => (wt_pos k V).le
  refine ⟨∅,?_,wt_pos k ∅⟩
  apply mem_filter.mpr; refine ⟨?_,by simp⟩
  apply mem_filter.mpr; exact ⟨mem_univ _,by simp [UpperClosed]⟩

theorem band {n k L : ℕ} (ground : Fintype.card α=n) (ev : n=2*k) (big : 1024≤n)
    (large : (threshold B)^100≤n) (sq : L^2≤n) (long : 8*262144≤L) :
    logb 2 (Ob α k L) ≤ constant*(n.choose k:ℝ)/n := by
  let K : ℝ := n.choose k
  have base := CoarseBandSetup.band (α:=α) ground ev big large sq long
  have inject := block_le_independent (α:=α) k L
  rw [ground] at inject
  have ob := ob_pos (α:=α) k L
  have pos : 0<(2:ℝ)^(n.choose k)*Ob α k L := by positivity
  have h := (log_le_iff_le_exp pos).mpr (inject.trans base)
  rw [log_mul (by positivity) ob.ne',log_pow] at h
  have z := taxes (K:=K) (by positivity) big large sq (by omega)
  rw [logb,div_le_iff₀ (show (0:ℝ)<log 2 by positivity)]
  change log (Ob α k L) ≤ constant*K/n*log 2
  have rhs : constant*K/n*log 2=log 2*(K*(1+TerminalPoolCount.constant/n))-K*log 2+10000*K/n := by
    unfold constant; field_simp; ring
  rw [rhs]; change K*log 2+log (Ob α k L) ≤ _ at h
  linarith only [h,z]

theorem square_root {n k : ℕ} (ground : Fintype.card α=n) (ev : n=2*k) (big : start≤n) :
    logb 2 (Ob α k n.sqrt) ≤ constant*(n.choose k:ℝ)/n := by
  have large := (le_max_left _ _).trans big
  have width := (le_max_right _ _).trans big
  change (8*262144+1024)^2 ≤ n at width
  have l : 8*262144+1024 ≤ n.sqrt := Nat.le_sqrt.mpr (by simpa [pow_two] using width)
  apply band ground ev (by omega) large _ (by omega)
  simpa [pow_two] using Nat.sqrt_le n

end SharpSquareRootBlock
