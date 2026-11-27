import ClosureSystems.WindowFeeAverage
import ClosureSystems.WindowMultiplicityBounds

/-! Combine the seven coefficient estimates with the integer window
multiplicities. The result separates the sparse row-size term from the
summable cost per rank. -/
open Real WindowFeeAverage AdjacentWindowScale
namespace AdjacentErrorBudget

theorem sum {n k p q light : ℕ} (d : Design n k)
    (hn : 0<n) (rank : d.l+d.j=k+1) (s2 : 2≤d.j+1) (rn : k+2≤n)
    (low : n≤3*(k+1)) (high : n≤3*(n-(k+2))) (bl : 1≤d.B) (ls : light≤p)
    (C : ℝ) (cc : 1≤C)
    (matching : ((d.j+1:ℕ):ℝ)*perLower d.cut n ≤ C)
    (few : ((d.j+1:ℕ):ℝ)*(d.ρ*d.c+d.η*d.B) ≤ C)
    (lightCost : ((d.j+1:ℕ):ℝ)*exp (-d.t) ≤ C)
    (advice : ((d.j+1:ℕ):ℝ)*adviceFactor d n ≤ C)
    (atyp : (n:ℝ)*exp (-((d.j+1:ℕ):ℝ)/(64*d.B^2)) ≤ C)
    (fixedCost : fixed d.cut n ≤ C*sqrt n)
    (coreCost : ((d.j+1:ℕ):ℝ)^2*((d.draws:ℝ)*log 2+4/n) ≤ C*sqrt n) :
    rawError d n p q light/((k+2).choose d.l:ℝ) ≤
      20*d.V*C*((p:ℝ)+q)/n + 27*d.V*C*(n.choose (n/2):ℝ)/((n:ℝ)*sqrt n) := by
  let M : ℝ := (k+2).choose d.l
  let N : ℝ := (k+1).choose d.l
  let s : ℝ := (d.j+1:ℕ)
  let r : ℝ := (k+2:ℕ)
  let K : ℝ := n.choose (n/2)
  have mp : 0<M := by dsimp [M]; exact_mod_cast Nat.choose_pos (show d.l≤k+2 by omega)
  have np : (0:ℝ)<n := by exact_mod_cast hn
  have rp : 0<r := by dsimp [r]; positivity
  have sp : 0<s := by dsimp [s]; positivity
  have vr : 1≤d.V := by unfold Design.V; linarith
  have vp : 0≤d.V := by linarith
  have cp : 0≤C := by linarith
  have lp : 0≤log (2:ℝ) := log_nonneg (by norm_num)
  have lu : log (2:ℝ)≤1 := by linarith [Real.log_two_lt_d9]
  have cap : (n:ℝ)≤3*r := by dsimp [r]; exact_mod_cast (show n≤3*(k+2) by omega)
  have sr := d.ratio rank
  change (r/s)*N=M at sr
  have ratio : N/M=s/r := by field_simp at sr ⊢; linarith only [sr]
  have wi : (n:ℝ)^2*(n.choose d.l:ℝ)≤18*M*K := by
    dsimp only [M,K]
    exact_mod_cast WindowMultiplicityBounds.window (show d.l+2≤k+2 by omega) rn high
  have co : (n:ℝ)^2*(k.choose d.l:ℝ)≤9*M*s^2 := by
    dsimp only [M,s]
    exact_mod_cast WindowMultiplicityBounds.core rank low
  have cb : (n.choose k:ℝ)≤K := by dsimp only [K]; exact_mod_cast Nat.choose_le_middle k n
  have ls' : (light:ℝ)≤p := by exact_mod_cast ls
  have ssq : (sqrt n)^2=n := sq_sqrt np.le
  have sqp : 0<sqrt (n:ℝ) := sqrt_pos.mpr np
  have win : fixed d.cut n*(n.choose d.l:ℝ)/M≤18*C*K/((n:ℝ)*sqrt n) := by
    have z := mul_le_mul_of_nonneg_right fixedCost (show (0:ℝ)≤n.choose d.l by positivity)
    have h := mul_le_mul_of_nonneg_left wi (show 0≤C*sqrt n by positivity)
    apply (div_le_div_iff₀ mp (mul_pos np sqp)).mpr
    have h' := mul_le_mul_of_nonneg_right z (mul_nonneg np.le sqp.le)
    nlinarith only [h',mul_le_mul_of_nonneg_left wi cp,congrArg (fun x : ℝ => C*(n:ℝ)*(n.choose d.l:ℝ)*x) ssq]
  let v := (d.draws:ℝ)*log 2+4/n
  have v0 : 0≤v := by dsimp [v]; positivity
  have core : (k.choose d.l:ℝ)*(n.choose k:ℝ)*v/M ≤ 9*C*K/((n:ℝ)*sqrt n) := by
    have z := mul_le_mul_of_nonneg_right co (show 0≤(n.choose k:ℝ)*v by positivity)
    have h := mul_le_mul_of_nonneg_left coreCost (show 0≤9*M*(n.choose k:ℝ) by positivity)
    change s^2*v ≤ C*sqrt n at coreCost
    have first : (n:ℝ)^2*((k.choose d.l:ℝ)*(n.choose k:ℝ)*v)≤9*M*C*sqrt n*K := calc
      _ ≤ 9*M*s^2*((n.choose k:ℝ)*v) := by linarith only [z]
      _ ≤ 9*M*C*sqrt n*(n.choose k:ℝ) := by
        have h' := mul_le_mul_of_nonneg_left coreCost (show 0≤9*M*(n.choose k:ℝ) by positivity)
        linarith only [h']
      _ ≤ _ := by gcongr
    apply (div_le_div_iff₀ mp (mul_pos np sqp)).mpr
    apply le_of_mul_le_mul_left _ sqp
    nlinarith only [first,congrArg (fun x : ℝ => (k.choose d.l:ℝ)*(n.choose k:ℝ)*v*(n:ℝ)*x) ssq]
  have rate (f : ℝ) (h : s*f≤C) : (N/M)*f≤3*C/n := by
    rw [ratio,div_mul_eq_mul_div,div_le_div_iff₀ rp np]
    have a := mul_le_mul_of_nonneg_right h np.le
    have b := mul_le_mul_of_nonneg_left cap cp
    linarith only [a,b]
  have a := rate _ matching
  have b := rate _ few
  have c := rate _ lightCost
  have e := rate _ advice
  have t : exp (-((d.j+1:ℕ):ℝ)/(64*d.B^2))≤C/n := by
    apply (le_div_iff₀ np).mpr; linarith only [atyp]
  have rows := mul_le_mul_of_nonneg_right a (show 0≤d.V*(p:ℝ) by positivity)
  have few' := mul_le_mul_of_nonneg_right b (show 0≤4*(p:ℝ)*log 2 by positivity)
  have lgt := mul_le_mul_of_nonneg_right c (show 0≤d.V*(light:ℝ) by positivity)
  have adv := mul_le_mul_of_nonneg_right e (show 0≤d.V*(q:ℝ)*log 2 by positivity)
  have exc := mul_le_mul_of_nonneg_right t (show 0≤2*d.V*(q:ℝ)*log 2 by positivity)
  have w' := mul_le_mul_of_nonneg_left win vp
  have c' := mul_le_mul_of_nonneg_left core vp
  have hub : ((light:ℝ)*d.V)*(C/n) ≤ ((p:ℝ)*d.V)*(C/n) := by gcongr
  have f1 : ((p:ℝ)*log 2)*(C/n)≤((p:ℝ)*d.V)*(C/n) := by gcongr; exact lu.trans vr
  have f2 : (q:ℝ)*d.V*log 2*(C/n)≤(q:ℝ)*d.V*(C/n) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity); simpa using mul_le_mul_of_nonneg_left lu (show 0≤(q:ℝ)*d.V by positivity)
  change rawError d n p q light/M ≤ 20*d.V*C*((p:ℝ)+q)/n + 27*d.V*C*K/((n:ℝ)*sqrt n)
  unfold rawError
  change (d.V*(fixed d.cut n*(n.choose d.l:ℝ)+perLower d.cut n*N*p)+
    4*(d.ρ*d.c+d.η*d.B)*N*p*log 2+
    d.V*(N*light*exp (-d.t)+N*q*adviceFactor d n*log 2+(k.choose d.l:ℝ)*(n.choose k:ℝ)*v)+
    d.V*(q*(2*M*exp (-((d.j+1:ℕ):ℝ)/(64*d.B^2))))*log 2)/M ≤ _
  have cancel : M*M⁻¹=1 := mul_inv_cancel₀ mp.ne'
  have tail := congrArg (fun z : ℝ => z*(2*d.V*q*exp (-((d.j+1:ℕ):ℝ)/(64*d.B^2))*log 2)) cancel
  have non : 0≤d.V*(C/n)*((p:ℝ)+q) := by positivity
  simp only [div_eq_mul_inv] at rows few' lgt adv exc w' c' hub f1 f2 tail non ⊢
  linarith only [rows,few',lgt,adv,exc,w',c',hub,f1,f2,tail,non,
    mul_nonneg (show 0≤d.V*(C*(n:ℝ)⁻¹) by positivity) (show (0:ℝ)≤q by positivity)]

end AdjacentErrorBudget
