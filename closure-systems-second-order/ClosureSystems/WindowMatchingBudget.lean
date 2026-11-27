import ClosureSystems.LeafMatchingActual
import ClosureSystems.MatchingBinomialBudget

/-! An explicit bound on the entropy available to the selected large-leaf
sites in a core window. It involves the number of leaf vertices V, their
maximum incidence d, and the minimum number a of leaves at each site. -/
open Finset Real LinearLeafPivot LeafMatchingCount LeafMatchingActual MatchingBinomialBudget
open scoped Classical
namespace WindowMatchingBudget
variable {E V : Type*} [DecidableEq E] [DecidableEq V] [Fintype V]

theorem log_count (L : E → Finset V) (U : Finset E) {a d : ℕ}
    (vpos : 0<Fintype.card V) (ha : 1≤a) (hd : 1≤d)
    (sizes : ∀ e ∈ U, a≤#(L e)) (degrees : ∀ v, deg L U v≤d)
    (lin : ∀ e ∈ U, ∀ f ∈ U, e≠f → #(L e ∩ L f)≤1) :
    log (#(matchings L U):ℝ) ≤ (2*(Fintype.card V:ℝ)/a+1)*log 2 +
      (4*(Fintype.card V:ℝ)/(a:ℝ)^2*log d+1)*log ((a:ℝ)*d) + (Fintype.card V:ℝ)/(a:ℝ)^2 := by
  let v : ℝ := Fintype.card V
  let y : ℝ := (a:ℝ)*d
  let z : ℝ := (a:ℝ)^2/(2*v)
  let R := ⌈2*v/a⌉₊
  let j := ⌈4*v/(a:ℝ)^2*log d⌉₊
  have vp : 0<v := by dsimp [v]; exact_mod_cast vpos
  have ap : (1:ℝ)≤a := by exact_mod_cast ha
  have dp : (1:ℝ)≤d := by exact_mod_cast hd
  have a0 : (0:ℝ)<a := by linarith
  have d0 : (0:ℝ)<d := by linarith
  have y1 : 1≤y := one_le_mul_of_one_le_of_one_le ap dp
  have zp : 0<z := by dsimp [z]; positivity
  have dl := log_nonneg dp
  have logy := log_nonneg y1
  have log2 : 0≤log 2 := log_nonneg (by norm_num)
  have rlow : 2*v≤(a:ℝ)*R := by
    have h := (div_le_iff₀ a0).mp (Nat.le_ceil (2*v/a)); linarith
  have rnat : 2*Fintype.card V≤a*R := by dsimp [v] at rlow; exact_mod_cast rlow
  have rhi : (R:ℝ)≤2*v/a+1 := (Nat.ceil_lt_add_one (by positivity : 0≤2*v/a)).le
  have jhi : (j:ℝ)≤4*v/(a:ℝ)^2*log d+1 := (Nat.ceil_lt_add_one (by positivity : 0≤4*v/(a:ℝ)^2*log d)).le
  have count_pos : (0:ℝ)<#(matchings L U) := by
    apply Nat.cast_pos.mpr (card_pos.mpr ⟨∅,?_⟩)
    simp [matchings]
  have c : (a:ℝ)*#U≤v*d := by dsimp [v]; exact_mod_cast incidence L U sizes degrees
  have last : (#U:ℝ)/y≤v/(a:ℝ)^2 := by
    dsimp [y]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left c a0.le]
  change log (#(matchings L U):ℝ) ≤ (2*v/a+1)*log 2+(4*v/(a:ℝ)^2*log d+1)*log y+v/(a:ℝ)^2
  by_cases huge : 2*Fintype.card V<a^2
  · have h := small L U sizes lin rnat huge
    have hr : (#(matchings L U):ℝ)≤(2:ℝ)^R := by exact_mod_cast h
    have l := log_le_log count_pos hr
    rw [log_pow] at l
    exact l.trans ((mul_le_mul_of_nonneg_right rhi log2).trans (by
      have h1 : 0≤(4*v/(a:ℝ)^2*log d+1)*log y := by positivity
      have h2 : 0≤v/(a:ℝ)^2 := by positivity
      linarith))
  have z1 : z≤1 := by
    dsimp [z,v]; rw [div_le_one (by positivity)]
    exact_mod_cast le_of_not_gt huge
  have jlo := Nat.le_ceil (4*v/(a:ℝ)^2*log d)
  have eq : (4*v/(a:ℝ)^2*log d)*(z/2)=log d := by dsimp [z]; field_simp; ring
  have depth : log d ≤ (j:ℝ)*log (1+z) := by
    rw [← eq]; exact mul_le_mul jlo (logGrowth zp.le z1) (by positivity) (by positivity)
  have grows : (d:ℝ)≤(1+z)^j := by
    rw [← log_le_log_iff d0 (by positivity),log_pow]; exact depth
  have uR : (#U:ℝ)≤(R:ℝ)*d := by
    apply le_of_mul_le_mul_left _ a0
    nlinarith [mul_le_mul_of_nonneg_right rlow d0.le, mul_nonneg vp.le d0.le]
  have fb := finite L U vpos sizes lin rnat (uR.trans (mul_le_mul_of_nonneg_left grows (by positivity)))
  have realb : (#(matchings L U):ℝ)≤(2:ℝ)^R*(initialSum #U j:ℝ) := by exact_mod_cast fb
  have upper := realb.trans (mul_le_mul_of_nonneg_left (tilt #U j y1) (by positivity))
  have logs := log_le_log count_pos upper
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (exp_ne_zero _),
    log_pow,log_pow,log_exp] at logs
  linarith only [logs,mul_le_mul_of_nonneg_right rhi log2,mul_le_mul_of_nonneg_right jhi logy,last]

end WindowMatchingBudget
