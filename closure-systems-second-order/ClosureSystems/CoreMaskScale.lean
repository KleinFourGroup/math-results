import ClosureSystems.CoreMaskCode

/-! A graph on at most n vertices, a minimum good degree g, and s samples
with s*g at least 4n log n give the required inverse-degree price per
directed disagreement. The law can have any nonnegative total mass. -/
open Finset Real SplitEntropy FirstNeighborSample PredictiveMaskEntropy
open scoped Classical
namespace CoreMaskScale
variable {V I : Type*} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype I]

lemma miss {n N g s : ℕ} (hn : 2≤n) (hg : 0<g) (hgn : g≤N) (hN : N≤n)
    (hs : 4*(n:ℝ)*log n ≤ (s:ℝ)*g) :
    (1-(g:ℝ)/(N:ℝ))^s ≤ 1/(n:ℝ)^4 := by
  have Npos : (0:ℝ)<N := by exact_mod_cast hg.trans_le hgn
  have npos : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  have pos : 0≤1-(g:ℝ)/(N:ℝ) := sub_nonneg.mpr ((div_le_one Npos).mpr (by exact_mod_cast hgn))
  have e := Real.add_one_le_exp (-(g:ℝ)/(N:ℝ))
  have pp := pow_le_pow_left₀ pos (show 1-(g:ℝ)/N ≤ exp (-(g:ℝ)/N) by convert e using 1; ring) s
  rw [← exp_nat_mul] at pp
  have nl : 0≤log (n:ℝ) := log_nonneg (by exact_mod_cast (show 1≤n by omega))
  have nm : (N:ℝ)≤n := by exact_mod_cast hN
  have bound : (s:ℝ)*(-(g:ℝ)/N) ≤ -(4*log n) := by
    rw [← mul_div_assoc,div_le_iff₀ Npos]
    nlinarith [mul_nonneg (sub_nonneg.mpr nm) nl]
  apply pp.trans ((exp_le_exp.mpr bound).trans_eq ?_)
  rw [exp_neg,show 4*log (n:ℝ) = (4:ℕ)*log (n:ℝ) by norm_num,exp_nat_mul,exp_log npos,one_div]

lemma baseCost {n : ℝ} (hn : 2≤n) : -log (1-1/n^2) ≤ 2/n^2 := by
  have hn2 : 2≤n^2 := by nlinarith [sq_nonneg (n-2)]
  have nm : 0 < 1-1/n^2 := by apply sub_pos.mpr; apply (div_lt_one (by positivity)).mpr; linarith
  rw [← log_inv]
  apply (log_le_sub_one_of_pos (inv_pos.mpr nm)).trans
  rw [inv_eq_one_div,sub_le_iff_le_add,div_le_iff₀ nm]
  field_simp
  nlinarith

theorem charge (G : Finset V) (neighbors : V → Finset V) (mask : I → V → Bool)
    (w : I → ℝ) (hw : ∀ i, 0≤w i) {n s g : ℕ} (hn : 2≤n)
    (hN : Fintype.card V≤n) (hg : 0<g) (hgn : g≤Fintype.card V)
    (degree : ∀ v ∈ G, g≤#(neighbors v)) (hs : 4*(n:ℝ)*log n≤(s:ℝ)*g) :
    potential (law (fun i (v : G) => mask i v) w) ≤
      mass w*((s:ℝ)*log 2+4/n)+ (2*log n)/(g:ℝ)*
        (∑ i, w i*(∑ v ∈ G, (#(disagree (neighbors v) (mask i) v):ℝ))) := by
  have nn : (2:ℝ)≤n := by exact_mod_cast hn
  have np : (0:ℝ)<n := by linarith
  have np2 : (1:ℝ)<(n:ℝ)^2 := by nlinarith [sq_nonneg ((n:ℝ)-2)]
  have hp : 0<(1:ℝ)/(n:ℝ)^2 := by positivity
  have hp1 : (1:ℝ)/(n:ℝ)^2<1 := (div_lt_one (by positivity)).mpr np2
  have b := CoreMaskCode.bound G neighbors mask w hw s hg degree hp hp1
  have ln : 0≤log (n:ℝ) := log_nonneg (by linarith)
  have gc : (#G:ℝ)≤n := by exact_mod_cast G.card_le_univ.trans hN
  have rate : -log (1/(n:ℝ)^2)=2*log n := by rw [one_div,log_inv,log_pow]; push_cast; ring
  rw [rate] at b
  have maskCost : (#G:ℝ)*(-log (1-1/(n:ℝ)^2)) ≤ 2/n := by
    calc _ ≤ (#G:ℝ)*(2/(n:ℝ)^2) := mul_le_mul_of_nonneg_left (baseCost nn) (by positivity)
         _ ≤ (n:ℝ)*(2/(n:ℝ)^2) := mul_le_mul_of_nonneg_right gc (by positivity)
         _ = _ := by field_simp
  have missFee : 2*log n*((#G:ℝ)*(1-(g:ℝ)/(Fintype.card V:ℝ))^s) ≤ 2/n := by
    have l := log_le_sub_one_of_pos np
    have init : 0≤1-(g:ℝ)/(Fintype.card V:ℝ) := sub_nonneg.mpr ((div_le_one (by exact_mod_cast Fintype.card_pos)).mpr (by exact_mod_cast hgn))
    calc _ ≤ 2*log n*((n:ℝ)*(1/(n:ℝ)^4)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul gc (miss hn hg hgn hN hs) (pow_nonneg init _) np.le) (by positivity)
         _ ≤ 2*(n:ℝ)*((n:ℝ)*(1/(n:ℝ)^4)) := by gcongr; linarith
         _ ≤ _ := by field_simp; nlinarith [sq_nonneg ((n:ℝ)-1)]
  have b1 := mul_le_mul_of_nonneg_left maskCost (mass_nonneg hw)
  have b2 := mul_le_mul_of_nonneg_left missFee (mass_nonneg hw)
  apply b.trans
  ring_nf at b1 b2 ⊢
  linarith only [b1,b2]

end CoreMaskScale
