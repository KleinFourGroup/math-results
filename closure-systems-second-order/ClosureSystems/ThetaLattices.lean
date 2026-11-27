import ClosureSystems.ThetaGlobal
import ClosureSystems.T1Closure.SecondOrder
/-! Consequences for Davis's original unlabelled lattice count a(n).
The orbit loss is kept in a finite inequality, then absorbed on the
scale K/n. The same constants cover every intermediate labelled count. -/
open Real Davis Filter
namespace ThetaLattices

lemma orbit_lower (n : ℕ) (hn : 4 ≤ n) :
    let K : ℝ := n.choose (n/2)
    0 < a n ∧ K+K/(n+2)-1-(n:ℝ)^2 ≤ logb 2 (a n:ℝ) := by
  let k := n.choose (n/2)
  let v := k/(n+2)
  have h := fact_mul_two_pow_le_a n hn
  change 2^(k+v)≤n.factorial*a n at h
  have ap : 0 < a n := by
    by_contra! z; have ne : a n=0 := by omega
    rw [ne,mul_zero] at h; exact (Nat.not_le.mpr (Nat.two_pow_pos _)) h
  have ar : (0:ℝ)<a n := by exact_mod_cast ap
  have fp : (0:ℝ)<n.factorial := by exact_mod_cast Nat.factorial_pos n
  have le : (2:ℝ)^(k+v) ≤ (n.factorial:ℝ)*(a n:ℝ) := by exact_mod_cast h
  have lg := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) le
  rw [logb_mul fp.ne' ar.ne',logb_pow,logb_self_eq_one (by norm_num),mul_one,Nat.cast_add] at lg
  have f := (logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) fp).mpr (fact_le_two_pow_sq n)
  have rem := Nat.mod_lt k (by omega : 0<n+2)
  have md := Nat.mod_add_div k (n+2)
  have floorN : k≤(v+1)*(n+2) := by dsimp [v]; nlinarith only [rem,md]
  have fr : (k:ℝ)≤((v:ℝ)+1)*((n:ℝ)+2) := by exact_mod_cast floorN
  have pr := (div_le_iff₀ (by positivity : (0:ℝ)<n+2)).mpr fr
  refine ⟨ap,?_⟩; change (k:ℝ)+k/(n+2)-1-(n:ℝ)^2 ≤ _
  linarith only [pr,lg,f]

lemma fourth (n : ℕ) (hn : 64≤n) : let K : ℝ := n.choose (n/2)
    K/(4*n) ≤ K/(n+2)-1-(n:ℝ)^2 := by
  let K : ℝ := n.choose (n/2)
  have growth := (LowerRankFar.growth hn).trans (two_pow_le_succ_mul_choose n)
  have p : 4*n*(1+n^2)*(n+1)≤(n+1)^8 := by ring_nf; omega
  have small : 4*n*(1+n^2)≤n.choose (n/2) := by
    apply Nat.le_of_mul_le_mul_right (c:=n+1) _ (by omega)
    simpa [Nat.mul_comm (n+1)] using p.trans growth
  have cap : 4*(n:ℝ)*(1+(n:ℝ)^2)≤K := by dsimp [K]; exact_mod_cast small
  have nr : (2:ℝ)≤n := by exact_mod_cast (show 2≤n by omega)
  have np : (0:ℝ)<n := by linarith
  have hd : (n:ℝ)+2≤2*n := by linarith
  have inc := div_le_div_of_nonneg_left (show 0≤K by positivity) (show 0<(n:ℝ)+2 by positivity) hd
  have loss : 1+(n:ℝ)^2 ≤ K/(4*n) := (le_div_iff₀ (by positivity)).mpr (by linarith only [cap])
  have eq : K/(2*n)=2*(K/(4*n)) := by ring
  change K/(4*n) ≤ K/(n+2)-1-(n:ℝ)^2
  rw [eq] at inc; linarith only [loss,inc]

theorem all_counts : ∃ (n₀ : ℕ) (C : ℝ), 0<C ∧ ∀ n≥n₀, ∀ X : ℕ,
    a n ≤ X → X ≤ N n →
    let K : ℝ := n.choose (n/2)
    K+K/(4*n) ≤ logb 2 (X:ℝ) ∧ logb 2 (X:ℝ) ≤ K+C*K/n := by
  obtain ⟨n₀,C,cp,h⟩ := ThetaGlobal.theta
  refine ⟨max n₀ 64,C,cp,?_⟩
  intro n hn X ax xn
  have ge : 64≤n := (le_max_right _ _).trans hn
  obtain ⟨ap,lb⟩ := orbit_lower n (by omega)
  have rr : (0:ℝ)<a n := by exact_mod_cast ap
  have rx : (a n:ℝ)≤X := by exact_mod_cast ax
  have lo := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) rr rx
  have hi := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (rr.trans_le rx) (show (X:ℝ)≤N n by exact_mod_cast xn)
  have q := fourth n ge
  exact ⟨by dsimp only at lb q ⊢; linarith only [q,lb,lo],hi.trans (h n ((le_max_left _ _).trans hn)).2⟩

theorem lattices : ∃ (n₀ : ℕ) (C : ℝ), 0<C ∧ ∀ n≥n₀,
    let K : ℝ := n.choose (n/2)
    K+K/(4*n) ≤ logb 2 (a n:ℝ) ∧ logb 2 (a n:ℝ) ≤ K+C*K/n := by
  obtain ⟨n₀,C,h,p⟩ := all_counts
  exact ⟨n₀,C,h,fun n hn => p n hn _ le_rfl ((a_le_L n).trans ((L_le_M n).trans (M_le_N n)))⟩

/-- Beyond 64 points the factorial and integer rounding losses together
cost at most K/n². Replacing n+2 by n accounts for another 2K/n². -/
theorem orbit_coefficient (n : ℕ) (hn : 64 ≤ n) :
    let K : ℝ := n.choose (n/2)
    K+K/n-3*K/(n:ℝ)^2 ≤ logb 2 (a n:ℝ) := by
  let K : ℝ := n.choose (n/2)
  have growth := (LowerRankFar.growth hn).trans (two_pow_le_succ_mul_choose n)
  have p : n^2*(1+n^2)*(n+1) ≤ (n+1)^8 := by ring_nf; omega
  have small : n^2*(1+n^2) ≤ n.choose (n/2) := by
    apply Nat.le_of_mul_le_mul_right (c:=n+1) _ (by omega)
    simpa [Nat.mul_comm (n+1)] using p.trans growth
  have cap : (n:ℝ)^2*(1+(n:ℝ)^2) ≤ K := by dsimp [K]; exact_mod_cast small
  have nr : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have price : 1+(n:ℝ)^2 ≤ K/(n:ℝ)^2 :=
    (le_div_iff₀ (by positivity)).mpr (by linarith only [cap])
  have diff : K/(n:ℝ)-K/((n:ℝ)+2)=2*K/((n:ℝ)*(n+2)) := by field_simp; ring
  have den : (n:ℝ)^2 ≤ (n:ℝ)*(n+2) := by nlinarith only [nr.le]
  have frac := div_le_div_of_nonneg_left (show 0 ≤ 2*K by positivity) (show 0<(n:ℝ)^2 by positivity) den
  have lo := (orbit_lower n (by omega)).2
  change K+K/((n:ℝ)+2)-1-(n:ℝ)^2 ≤ _ at lo
  change K+K/n-3*K/(n:ℝ)^2 ≤ _
  simp only [div_eq_mul_inv] at diff frac price lo ⊢
  linarith only [lo,price,diff,frac]

/-- Every intermediate count has normalized lower liminf at least one,
expressed as an eventual inequality for each positive epsilon. -/
theorem lower_liminf (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ X : ℕ, a n ≤ X →
      let K : ℝ := n.choose (n/2)
      K+(1-ε)*K/n ≤ logb 2 (X:ℝ) := by
  obtain ⟨t,ht⟩ := exists_nat_gt (3/ε)
  filter_upwards [eventually_ge_atTop (max t 64)] with n hn
  intro X ax
  have ge : 64 ≤ n := (le_max_right _ _).trans hn
  have tr : (t:ℝ) ≤ n := by exact_mod_cast (le_max_left t 64).trans hn
  have lim := (div_lt_iff₀ ep).mp (ht.trans_le tr)
  have nr : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  let K : ℝ := n.choose (n/2)
  have p := mul_le_mul_of_nonneg_right lim.le (show 0 ≤ K/(n:ℝ)^2 by positivity)
  have eq : (n:ℝ)*ε*(K/(n:ℝ)^2)=ε*K/(n:ℝ) := by field_simp
  rw [eq] at p
  have lb := orbit_coefficient n ge
  have ap : (0:ℝ)<a n := by exact_mod_cast (orbit_lower n (by omega)).1
  have hi := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) ap (show (a n:ℝ)≤X by exact_mod_cast ax)
  change K+K/n-3*K/(n:ℝ)^2 ≤ _ at lb
  change K+(1-ε)*K/n ≤ _
  simp only [div_eq_mul_inv] at p lb ⊢
  linarith only [p,lb,hi]

/-- The former leading-order hypothesis on labelled families follows from Θ. -/
theorem alekseev : AlekseevStrong := by
  obtain ⟨n₀,C,cp,h⟩ := ThetaGlobal.theta
  intro ε ep
  obtain ⟨t,ht⟩ := exists_nat_gt (C/ε)
  filter_upwards [eventually_ge_atTop (max n₀ t)] with n hn
  let K : ℝ := n.choose (n/2)
  have ub := (h n ((le_max_left _ _).trans hn)).2
  have tn : (t:ℝ)≤n := by exact_mod_cast (le_max_right n₀ t).trans hn
  have lim := (div_lt_iff₀ ep).mp (ht.trans_le tn)
  have nr : (0:ℝ)<n := by by_contra! ne; nlinarith only [lim,mul_nonpos_of_nonneg_of_nonpos ep.le ne,cp]
  have rate : C/(n:ℝ)≤ε := (div_le_iff₀ nr).mpr (by linarith only [lim])
  have extra := mul_le_mul_of_nonneg_right rate (show 0≤K by positivity)
  have np : (0:ℝ)<N n := by exact_mod_cast one_le_N n
  apply (logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) np).mp
  change _ ≤ (1+ε)*K
  change _ ≤ K+C*K/n at ub
  simp only [div_eq_mul_inv] at ub extra
  linarith only [ub,extra]

end ThetaLattices
