import ClosureSystems.PolynomialWindowPrices
import ClosureSystems.WindowMultiplicityBounds
/-! Uniform full-row prices. The per-nonhub term has coefficient
O(1/n); the mask overhead and atypical columns cost O(K/n^{3/2}). -/
open Finset Real PolynomialWindowScales AdjacentWindowScale WindowFeeAverage
namespace NonhubScales

theorem bounds4 {n a : ℕ} (large : (threshold 4)^100 ≤ n) (lo : n≤3*(a+1))
    (hi : n≤3*(n-(a+2))) (rin : a+2≤n) :
    let d := design 4 n a
    let N : ℝ := (a+1).choose d.l
    let M : ℝ := (a+2).choose d.l
    let K : ℝ := n.choose (n/2)
    let f := d.V*perLower d.cut n+4*(d.ρ*d.c+d.η*d.B)*log 2
    0<M ∧ d.g≤n-(a+1) ∧ d.u≤1/((n-(a+1):ℕ):ℝ) ∧
    f*N ≤ M*(100000000/(n:ℝ)) ∧
    d.V*fixed d.cut n*(n.choose d.l:ℝ)+
      d.V*((a.choose d.l:ℝ)*(n.choose a:ℝ))*((d.draws:ℝ)*log 2+4/n)+
      d.V*((n.choose (a+2):ℝ)*(2*M*exp (-((d.j+1:ℕ):ℝ)/(64*d.B^2))))*log 2 ≤
        M*(100000*K/((n:ℝ)*sqrt n)) := by
  let d := design 4 n a
  let z := root n
  let s := width 4 z
  let N : ℝ := (a+1).choose d.l
  let M : ℝ := (a+2).choose d.l
  let K : ℝ := n.choose (n/2)
  have mid : n≤3*(a+2) := by omega
  have sc := PolynomialWindowScales.bounds 4 n large
  have vd := PolynomialWindowValid.valid (by decide : 1≤4) large mid rin
  have pr := PolynomialWindowPrices.prices (by decide : 1≤4) large mid rin
  obtain ⟨s2,su,ss⟩ := width_props sc (by decide : 1≤4) mid
  change 2 ≤ s at s2
  have zbig : 100000*(4+1)^2≤z := sc.large
  have z2 : 2≤z := sc.zlo
  have np : 0<n := by omega
  have nr : (0:ℝ)<n := by exact_mod_cast np
  have sr : (0:ℝ)<s := by exact_mod_cast (show 0<s by omega)
  have rr : ((a+2:ℕ):ℝ)>0 := by positivity
  have rank : d.l+d.j=a+1 := vd.2.1
  have se : d.j+1=s := by change s-1+1=s; omega
  have mp : 0<M := by dsimp [M]; exact_mod_cast Nat.choose_pos (by omega : d.l≤a+2)
  have rat := d.ratio rank
  change ((((a+2:ℕ):ℝ)/((d.j+1:ℕ):ℝ))*N)=M at rat
  rw [se,div_mul_eq_mul_div,div_eq_iff sr.ne'] at rat
  have v : d.V=5 := by norm_num [d,design,Design.V]
  have b : d.B=4 := rfl
  have g : 3*z^80 ≤ n := calc
    _ ≤ z*z^80 := Nat.mul_le_mul_right _ (by omega)
    _ = z^81 := by ring
    _ ≤ n := (Nat.pow_le_pow_right (by omega) (by decide : 81≤100)).trans sc.lower
  refine ⟨mp,by change z^80≤_; omega,?_,?_,?_⟩
  · change 1/((n:ℝ)*s)≤1/((n-(a+1):ℕ):ℝ)
    apply one_div_le_one_div_of_le (by exact_mod_cast (show 0<n-(a+1) by omega))
    have e : ((n-(a+1):ℕ):ℝ)≤n := by exact_mod_cast Nat.sub_le _ _
    have s1 : 1≤(s:ℝ) := by exact_mod_cast (show 1≤ s by omega)
    nlinarith only [e,mul_le_mul_of_nonneg_left s1 nr.le]
  · have m := pr.matching; have p := pr.small
    change ((d.j+1:ℕ):ℝ)*perLower d.cut n ≤ 1400000*d.B at m
    change ((d.j+1:ℕ):ℝ)*(d.ρ*d.c+d.η*d.B) ≤ 2*d.B at p
    rw [se,b] at m p
    have lg : log 2≤1 := by linarith [Real.log_two_lt_d9]
    have nn : 0≤(s:ℝ)*(d.ρ*d.c+d.η*d.B) := by dsimp [d,design,Design.ρ]; positivity
    have q := mul_le_mul_of_nonneg_left lg nn
    have price : (s:ℝ)*(d.V*perLower d.cut n+4*(d.ρ*d.c+d.η*d.B)*log 2)≤30000000 := by rw [v,b]; rw [b] at q; linarith only [m,p,q]
    have lr : (n:ℝ)≤3*((a+2:ℕ):ℝ) := by exact_mod_cast mid
    have cap := mul_le_mul_of_nonneg_left lr (show 0≤M by positivity)
    change _*N ≤ M*(100000000/(n:ℝ))
    rw [←mul_div_assoc,le_div_iff₀ nr]
    have e : (s:ℝ)*M=((a+2:ℕ):ℝ)*N := by linarith only [rat]
    have step : ((a+2:ℕ):ℝ)*N*(d.V*perLower d.cut n+4*(d.ρ*d.c+d.η*d.B)*log 2)≤M*30000000 := by
      rw [←e]; nlinarith only [mul_le_mul_of_nonneg_left price mp.le]
    have eq : M*30000000 ≤ (M*100000000/n)*((a+2:ℕ):ℝ) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ nr]; nlinarith only [cap, mul_nonneg mp.le rr.le]
    have main := step.trans eq
    have fin : (d.V*perLower d.cut n+4*(d.ρ*d.c+d.η*d.B)*log 2)*N ≤ M*100000000/n :=
      le_of_mul_le_mul_left (by nlinarith only [main] : ((a+2:ℕ):ℝ)*_ ≤ ((a+2:ℕ):ℝ)*(M*100000000/n)) rr
    exact (le_div_iff₀ nr).mp fin
  · let v0 := (d.draws:ℝ)*log 2+4/n
    have w := WindowMultiplicityBounds.window (l:=d.l) (r:=a+2) (by omega) rin hi
    have c := WindowMultiplicityBounds.core rank lo
    have wr : (n:ℝ)^2*(n.choose d.l:ℝ)≤18*M*K := by dsimp [M,K]; exact_mod_cast w
    have cr : (n:ℝ)^2*(a.choose d.l:ℝ)≤9*M*((d.j+1:ℕ):ℝ)^2 := by dsimp [M]; exact_mod_cast c
    have sqrtp : 0<sqrt (n:ℝ) := sqrt_pos.mpr nr
    have srn := sq_sqrt nr.le
    have f0 := pr.fixedCost; have cc := pr.coreCost
    change fixed d.cut n≤104*sqrt n at f0
    change ((d.j+1:ℕ):ℝ)^2*v0 ≤ 5*sqrt n at cc
    have k0 : (n.choose a:ℝ)≤K := by dsimp [K]; exact_mod_cast Nat.choose_le_middle a n
    have k1 : (n.choose (a+2):ℝ)≤K := by dsimp [K]; exact_mod_cast Nat.choose_le_middle (a+2) n
    have fv := mul_le_mul_of_nonneg_right f0 (show 0≤(n:ℝ)^2*(n.choose d.l:ℝ) by positivity)
    have ww := mul_le_mul_of_nonneg_left wr (show 0≤104*sqrt (n:ℝ) by positivity)
    have vpos : 0≤v0 := by dsimp [v0]; positivity
    have cv := mul_le_mul_of_nonneg_left cr vpos
    have cx := mul_le_mul_of_nonneg_left cc (show 0≤9*M by positivity)
    have cst : (n:ℝ)^2*(a.choose d.l:ℝ)*v0 ≤ 45*M*sqrt n := by nlinarith only [cv,cx]
    have ck := mul_le_mul cst k0 (by positivity) (by positivity)
    have zlarge : 1616≤(z:ℝ) := by exact_mod_cast (show 1616≤z by omega)
    have ln := sc.logs
    have expo : 2*log (n:ℝ) ≤ ((d.j+1:ℕ):ℝ)/(64*d.B^2) := by
      rw [se,b]; change 2*log (n:ℝ) ≤ (32*4*z^2:ℕ)/(64*(4:ℝ)^2)
      push_cast; nlinarith only [ln,mul_le_mul_of_nonneg_right zlarge (show (0:ℝ)≤z by positivity)]
    have ex : (n:ℝ)^2 ≤ exp (((d.j+1:ℕ):ℝ)/(64*d.B^2)) := by
      apply (log_le_iff_le_exp (by positivity)).mp; rw [log_pow]; exact expo
    have inv : (n:ℝ)^2*exp (-((d.j+1:ℕ):ℝ)/(64*d.B^2))≤1 := by
      rw [neg_div,exp_neg,←div_eq_mul_inv,div_le_one (exp_pos _)]; exact ex
    have lg : log 2≤1 := by linarith [Real.log_two_lt_d9]
    have ee := mul_le_mul inv k1 (by positivity) (by norm_num : (0:ℝ)≤1)
    have ee' := mul_le_mul ee lg (by positivity) (by positivity)
    have em := mul_le_mul_of_nonneg_left ee' mp.le
    have sn1 : (1:ℝ) ≤ sqrt (n:ℝ) := by rw [le_sqrt (by norm_num) nr.le]; exact_mod_cast (show 1^2≤n by omega)
    have ks := mul_le_mul_of_nonneg_left sn1 (show 0≤M*K by positivity)
    change _ ≤ M*(100000*K/((n:ℝ)*sqrt n))
    rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ sqrtp
    rw [mul_assoc _ _ (sqrt (n:ℝ)),mul_assoc (n:ℝ),←pow_two,srn,v]
    dsimp only [v0] at ck
    have pos : 0≤M*K*sqrt (n:ℝ) := by positivity
    dsimp only [M,K,d] at fv ww ck em ks pos ⊢
    linarith only [fv,ww,ck,em,ks,pos]
end NonhubScales
