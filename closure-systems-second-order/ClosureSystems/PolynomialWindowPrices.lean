import ClosureSystems.PolynomialWindowValid
import ClosureSystems.WindowFeeAverage

/-! Coefficient bounds for the normalized neighboring-row error. -/
open Real PolynomialWindowScales AdjacentWindowScale WindowFeeAverage
namespace PolynomialWindowPrices

structure Prices {n k : ℕ} (d : Design n k) : Prop where
  matching : ((d.j+1:ℕ):ℝ)*perLower d.cut n ≤ 1400000*d.B
  small : ((d.j+1:ℕ):ℝ)*(d.ρ*d.c+d.η*d.B) ≤ 2*d.B
  light : ((d.j+1:ℕ):ℝ)*exp (-d.t) ≤ 1
  advice : ((d.j+1:ℕ):ℝ)*adviceFactor d n ≤ 4*(2+d.B+2*d.B^2)
  atypical : (n:ℝ)*exp (-((d.j+1:ℕ):ℝ)/(64*d.B^2)) ≤ 1
  fixedCost : fixed d.cut n ≤ 104*sqrt n
  coreCost : ((d.j+1:ℕ):ℝ)^2*((d.draws:ℝ)*log 2+4/n) ≤ 5*sqrt n

theorem prices {B n k : ℕ} (b : 1≤B) (large : (threshold B)^100≤n)
    (mid : n≤3*(k+2)) (right : k+2≤n) : Prices (design B n k) := by
  let z := root n
  let s := width B z
  have a : Bounds B n z := bounds B n large
  obtain ⟨s2,su,ss⟩ := width_props a b mid
  change 2 ≤ s at s2; change s ≤ z^3 at su
  have zs := a.zlo; have zb := a.large
  have zd : (1:ℝ)≤z := by exact_mod_cast (show 1≤z by omega)
  have sd : (0:ℝ)<s := by exact_mod_cast (show 0<s by omega)
  have nd : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have bd : (0:ℝ)<B := by exact_mod_cast (show 0<B by omega)
  have rle : (k:ℝ)+2≤n := by exact_mod_cast right
  have mr : (n:ℝ)≤3*((k:ℝ)+2) := by exact_mod_cast mid
  have zm : (s:ℝ)≤(z:ℝ)^3 := by exact_mod_cast su
  have big : 100000*((B:ℝ)+1)^2≤z := by exact_mod_cast zb
  have sf : (s:ℝ)=32*(B:ℝ)*(z:ℝ)^2 := by simp [s,width]
  have lp := a.logs
  have pos := Real.log_nonneg (by exact_mod_cast (show 1≤n by omega) : (1:ℝ)≤n)
  have l2 : 1/2≤log (2:ℝ) := by linarith [Real.log_two_gt_d9]
  have l1 : log (2:ℝ)≤1 := by linarith [Real.log_two_lt_d9]
  have ll : log ((z:ℝ)^2*n) ≤ 103*(z:ℝ) := by
    rw [Real.log_mul (by positivity) nd.ne',Real.log_pow]
    norm_num; linarith [Real.log_le_sub_one_of_pos (by positivity : 0<(z:ℝ))]
  have poly (i j : ℕ) (h : i≤j) : (z:ℝ)^i≤(z:ℝ)^j := pow_le_pow_right₀ zd h
  have nx : (z:ℝ)^100≤n := by exact_mod_cast a.lower
  have upto (i : ℕ) (h : i≤100) := (poly i 100 h).trans nx
  have sr : (s:ℝ)≤n := zm.trans (upto 3 (by decide))
  have sqrtbound : (z:ℝ)^50≤ sqrt n := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    convert nx using 1 <;> ring
  have zsqr : (z:ℝ)≤ sqrt n := by simpa using (poly 1 50 (by decide)).trans sqrtbound
  have narrow : (s:ℝ)*(z:ℝ)^80≤n := calc
    _ ≤ (z:ℝ)^3*(z:ℝ)^80 := by gcongr
    _ = (z:ℝ)^83 := by ring
    _ ≤ _ := upto 83 (by decide)
  have sj : s-1+1=s := by omega
  have ex {u x : ℝ} (px : 0<x) (h : log x≤u) : x*exp (-u)≤1 := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_one (by positivity)]
    exact (Real.log_le_iff_le_exp px).mp h
  constructor
  · change ((s-1+1:ℕ):ℝ)*perLower (z^2) n ≤ 1400000*(B:ℝ)
    rw [sj,sf]; unfold perLower; push_cast
    have pr := mul_le_mul lp ll (Real.log_nonneg (show 1≤(z:ℝ)^2*n by
      calc (1:ℝ) = 1*1 := by norm_num
           _ ≤ (z:ℝ)^2*n := by gcongr <;> first | exact_mod_cast (show 1≤n by omega) | simpa using poly 0 2 (by decide))) (by positivity)
    have est : (z:ℝ)^2*(2/(z:ℝ)^2*log 2+4/((z:ℝ)^2)^2*log n*log ((z:ℝ)^2*n)+1/((z:ℝ)^2)^2)≤43000 := by
      field_simp; nlinarith only [pr,mul_le_mul_of_nonneg_right l1 (sq_nonneg (z:ℝ)),poly 0 2 (by decide)]
    nlinarith only [mul_le_mul_of_nonneg_left est (show (0:ℝ)≤32*B by positivity)]
  · change ((s-1+1:ℕ):ℝ)*((((k+2:ℕ):ℝ)/((s-1+1:ℕ):ℝ))*(B/n)+(1/(s:ℝ))*B)≤2*(B:ℝ)
    rw [sj]; push_cast; field_simp; linarith only [rle]
  · change ((s-1+1:ℕ):ℝ)*exp (-((((k+2:ℕ):ℝ)/((s-1+1:ℕ):ℝ))*log 2/(8*(1+(B:ℝ)))))≤1
    rw [sj]; apply ex sd; push_cast; field_simp
    have zz : 48*(1+(B:ℝ))≤z := by nlinarith
    have h : 48*(1+(B:ℝ))*(s:ℝ)^2≤n := calc
      _ ≤ (z:ℝ)*((z:ℝ)^3)^2 := by gcongr
      _ = (z:ℝ)^7 := by ring
      _ ≤ _ := upto 7 (by decide)
    have ls := Real.log_le_sub_one_of_pos sd
    have ls' := mul_le_mul_of_nonneg_right (show log (s:ℝ)≤ s by linarith) (show (0:ℝ)≤8*(1+(B:ℝ))*s by positivity)
    nlinarith only [h,mr,ls',mul_le_mul_of_nonneg_left l2 (show (0:ℝ)≤(k:ℝ)+2 by positivity)]
  · change ((s-1+1:ℕ):ℝ)*(4*(2*(n:ℝ)*(1/((n:ℝ)*s))+(B/n)+(B/n)^2*n*(z^80:ℕ)+(B/n)^2*(n:ℝ)^2/(((s-1:ℕ):ℝ)+1)))≤ _
    have sjr : ((s-1:ℕ):ℝ)+1=s := by exact_mod_cast sj
    rw [sj,sjr]; push_cast; change _≤4*(2+(B:ℝ)+2*(B:ℝ)^2)
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right sr bd.le,mul_le_mul_of_nonneg_right narrow (sq_nonneg (B:ℝ))]
  · change (n:ℝ)*exp (-((s-1+1:ℕ):ℝ)/(64*(B:ℝ)^2))≤1
    rw [sj,neg_div]; apply ex nd; apply (le_div_iff₀ (by positivity)).mpr
    have zlarge : 202*(B:ℝ)≤z := by nlinarith
    rw [sf]
    nlinarith only [mul_le_mul_of_nonneg_right lp (show (0:ℝ)≤64*(B:ℝ)^2 by positivity),
      mul_le_mul_of_nonneg_right zlarge (show (0:ℝ)≤32*(B:ℝ)*z by positivity)]
  · change fixed (z^2) n≤104*sqrt n; unfold fixed; push_cast
    linarith only [l1,ll,zd,zsqr]
  · change ((s-1+1:ℕ):ℝ)^2*((z^24:ℕ)*log 2+4/n)≤5*sqrt n
    rw [sj]; push_cast
    have frac : 4/(n:ℝ)≤4 := by apply (div_le_iff₀ nd).mpr; exact_mod_cast (show 4≤4*n by omega)
    have h : (z:ℝ)^24*log 2+4/n≤5*(z:ℝ)^24 := by
      nlinarith only [mul_le_mul_of_nonneg_left l1 (show (0:ℝ)≤(z:ℝ)^24 by positivity),frac,poly 0 24 (by decide)]
    calc
      _ ≤ ((z:ℝ)^3)^2*(5*(z:ℝ)^24) := by gcongr
      _ = 5*(z:ℝ)^30 := by ring
      _ ≤ _ := by gcongr; exact (poly 30 50 (by decide)).trans sqrtbound

end PolynomialWindowPrices
