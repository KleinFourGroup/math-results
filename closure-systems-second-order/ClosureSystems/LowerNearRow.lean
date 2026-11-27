import ClosureSystems.NonhubRow
import ClosureSystems.NonhubScales
import ClosureSystems.LowerRowLaw
/-! The rank imbalance pays the conditional nonhub expense below
the middle. Only a bounded number of near-balanced ranks need the
additional K/n term. -/
open Finset Real G2Product FullLowerGeometry LowerRowLaw SplitEntropy FarStarEntropy
open CoreFlowMoment WindowHubLeaves PolynomialWindowScales AdjacentWindowScale AtWindowGlobal WindowCoverWeights
open scoped Classical
namespace LowerNearRow
variable {α : Type} [Fintype α] [DecidableEq α]

theorem near {n a : ℕ} (ground : Fintype.card α=n) (large : (threshold 4)^100 ≤ n)
    (lo : n ≤ 3*(a+1)) (hi : n ≤ 3*(n-(a+2))) (below : a+2 ≤ n-(a+1))
    (thick : 3*(n-(a+1)) ≤ 4*(a+2)) :
    logb 2 (Zlev α (a+1):ℝ) ≤ (n.choose (a+2):ℝ)+
      400000*(n.choose (n/2):ℝ)/((n:ℝ)*sqrt n)+
      (if n-(a+1)-(a+2) < 200000000 then 400000000*(n.choose (n/2):ℝ)/n else 0) := by
  classical
  let i := a+1; let r := a+2; let D := n-i
  let P := rank α i; let Q := rank α (i+1)
  let W := w (α:=α) i
  let b : ℝ := (r:ℝ)/D
  let d := design 4 n a
  let M : ℝ := r.choose d.l
  let K : ℝ := n.choose (n/2)
  let m := law (α:=α) i; let Y := selected (α:=α) i
  let is := (univ : Finset Q).toList
  have big : i < Fintype.card α := by dsimp [i]; omega
  have rin : r ≤ n := by dsimp [r]; omega
  have dr : (0:ℝ) < D := by exact_mod_cast (show 0 < D by dsimp [D,i]; omega)
  have nr : (0:ℝ) < n := by exact_mod_cast (show 0 < n by dsimp [r] at rin; omega)
  have rr : (0:ℝ) < r := by dsimp [r]; positivity
  have bLo : (3/4:ℝ) ≤ b := by
    apply (le_div_iff₀ dr).mpr
    have x : 3*(D:ℝ) ≤ 4*(r:ℝ) := by dsimp [D,i,r]; exact_mod_cast thick
    linarith only [x]
  have bHi : b ≤ 1 := by apply (div_le_one dr).mpr; dsimp [r,D,i]; exact_mod_cast below
  have vd := PolynomialWindowValid.valid (by norm_num : 1 ≤ 4) large (by omega : n ≤ 3*(a+2)) rin
  obtain ⟨mp,gg,ul,per,fix⟩ := NonhubScales.bounds4 large lo hi rin
  change 0 < M at mp
  have hw (p : P) (q : Q) : 0 ≤ W p q := by unfold W w; split <;> positivity
  have cap (p : P) (q : Q) : W p q ≤ d.c := by
    change (if p.val⊆q.val then 1/((Fintype.card α-i:ℕ):ℝ) else 0) ≤ 4/(n:ℝ)
    rw [ground]; split
    · apply (div_le_div_iff₀ dr nr).mpr; have e : n ≤ 4*D := by dsimp [D,i]; omega
      exact_mod_cast (show 1*n ≤ 4*D by omega)
    · positivity
  have unit (p : P) : outgoing W p=1 := FullLowerGeometry.out big p
  have beq (q : Q) : incoming W q=b := by rw [show incoming W q=_ from FullLowerGeometry.inc q,ground]
  have nd : is.Nodup := Finset.nodup_toList _
  have allq : is.toFinset=univ := by simp [is]
  have hm (u : Outcomes α i) : 0 ≤ m u := by unfold m law; positivity
  have mu : 0 < mass m := by
    unfold mass; apply sum_pos'; · exact fun u _ => hm u
    refine ⟨⟨∅,mem_powerset.mpr (empty_subset _)⟩,mem_univ _,?_⟩; unfold m law; positivity
  have info := LowerRowLaw.info (α:=α) i big is allq
  let V := ∑ u,m u*(nonhubs i u:ℝ)
  have vn : 0 ≤ V := sum_nonneg fun u _ => mul_nonneg (hm u) (Nat.cast_nonneg _)
  have res := NonhubRow.row P Q W d vd (fun _ hp => rank_sz hp) (fun _ hp => rank_sz hp) ground.le hw cap
    (fun p q h => (positive big p q).mp h) (fun _ => b) (fun _ => bLo) (fun _ => bHi) (fun q => (beq q).le)
    (fun p => (unit p).le) Y is nd allq m hm unit beq (fun U hU => by
      have s2 := (width_props (PolynomialWindowScales.bounds 4 n large) (by norm_num : 1 ≤ 4) (by omega : n ≤ 3*(a+2))).1
      have jp : 0 < d.j := by change 0 < width 4 (root n)-1; omega
      exact FullLowerGeometry.advice_empty U _ (mem_powersetCard.mp hU).2 vd.2.1 jp d.rescale.le vd.2.2.2.2.1 (by rw [ground]; exact ul) (by rw [ground]; exact gg) big)
  let X : ℝ := n.choose i; let Z : ℝ := n.choose r
  have pc : (#P:ℝ)=X := by simp [P,rank,ground,X]
  have qc : (#Q:ℝ)=Z := by simp [Q,rank,ground,Z,i,r]
  have hubEq (u) : (#(hub W (Y u)):ℝ) = X-(nonhubs i u:ℝ) := by
    have eq := card_add_card_compl (hub W (Y u))
    rw [Fintype.card_coe] at eq
    have eq' : (#(hub W (Y u)):ℝ)+(nonhubs i u:ℝ)=#P := by exact_mod_cast eq
    linarith only [eq',pc]
  have sumH : (∑ u,m u*(#(hub W (Y u)):ℝ))=mass m*X-V := by simp_rw [hubEq,mul_sub]; rw [sum_sub_distrib,←sum_mul]; rfl
  have ord : ordered (fun q u => decide (q∈Y u)) (fun _ => b) is m=b*(mass m*log (Zlev α i)-V*log 2) := by
    have o := OrderedWindowEntropy.weights_scale b (fun _ : Q => (1:ℝ)) (fun q u => decide (q∈Y u)) is m
    simp only [mul_one] at o
    exact o.trans (congrArg (fun v : ℝ => b*v) info)
  try dsimp only at res
  have hV : (∑ u,m u*(#(hub W (Y u))ᶜ:ℝ))=V := rfl
  rw [ord,sumH,qc,ground,hV] at res
  have f' := mul_le_mul_of_nonneg_right per vn
  have t' := mul_le_mul_of_nonneg_left fix mu.le
  have agg : b*(mass m*log (Zlev α i)-V*log 2) ≤ 
      (100000000/(n:ℝ))*V + mass m*(100000*K/((n:ℝ)*sqrt n))+(mass m*X-V)*log 2 := by
    apply le_of_mul_le_mul_left _ mp
    change M*_ ≤ _ at res; change _*V ≤ M*(100000000/(n:ℝ))*V at f'
    dsimp only [M,X,Z,r,i,K,d] at *; linarith only [res,f',t']
  have zz : b*Z=X := by
    have id : Z*(r:ℝ)=X*(D:ℝ) := by dsimp [Z,X,D,r,i]; exact_mod_cast Nat.choose_succ_right_eq n (a+1)
    unfold b; field_simp; linarith only [id]
  have vub : V ≤ mass m*K := by
    have maxX : X ≤ K := by dsimp [X,K]; exact_mod_cast Nat.choose_le_middle i n
    have h := sum_le_sum (s:=univ) (fun u _ => mul_le_mul_of_nonneg_left
      (show (nonhubs i u:ℝ) ≤ K by
        have n0 : 0 ≤ (#(hub W (Y u)):ℝ) := by positivity
        linarith only [hubEq u,n0,maxX]) (hm u))
    rw [←sum_mul] at h; exact h
  have l2 : (1/2:ℝ) ≤ log 2 := by linarith only [Real.log_two_gt_d9]
  let E := 100000*K/((n:ℝ)*sqrt n)
  have ep : 0 ≤ E := by positivity
  have unitprice : 1/4 ≤ b*log 2 := by nlinarith only [mul_le_mul bLo l2 (by norm_num) (by linarith : 0 ≤ b)]
  have alt : (100000000/(n:ℝ))*V+(b-1)*log 2*V ≤ 
      if D-r < 200000000 then (100000000/(n:ℝ))*(mass m*K) else 0 := by
    split
    · have one := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr bHi) (show 0 ≤ log 2*V by positivity)
      nlinarith only [one,mul_le_mul_of_nonneg_left vub (show 0 ≤ 100000000/(n:ℝ) by positivity)]
    · rename_i gap
      have g : (200000000:ℝ) ≤ (D:ℝ)-r := by
        have e : 200000000 ≤ D-r := by omega
        have e' : (200000000:ℝ)+(r:ℝ) ≤ D := by exact_mod_cast (show 200000000+r ≤ D by omega)
        linarith only [e']
      have cD : (D:ℝ) ≤ n := by exact_mod_cast Nat.sub_le n i
      have step : 100000000/(n:ℝ) ≤ (1-b)*log 2 := by
        have h : 100000000/(n:ℝ) ≤ 100000000/(D:ℝ) := div_le_div_of_nonneg_left (by norm_num) dr cD
        have eq : (1-b)*log 2=(((D:ℝ)-r)*log 2)/D := by dsimp [b]; field_simp <;> ring
        rw [eq]; apply h.trans; apply div_le_div_of_nonneg_right _ dr.le
        nlinarith only [mul_le_mul g l2 (by norm_num) (by linarith only [g] : 0 ≤ (D:ℝ)-r)]
      nlinarith only [mul_le_mul_of_nonneg_right step vn]
  have bn : 0 < b*log 2 := by linarith
  rw [logb,div_le_iff₀ (show 0 < log (2:ℝ) by positivity)]
  have ee : 400000*K/((n:ℝ)*sqrt n)=4*E := by dsimp [E]; ring
  rw [ee]
  change log (Zlev α i) ≤ (Z+4*E+(if D-r < 200000000 then 400000000*K/n else 0))*log 2
  apply le_of_mul_le_mul_left _ (mul_pos mu (by linarith : 0 < b))
  have epay := mul_le_mul_of_nonneg_right unitprice (mul_nonneg mu.le ep)
  have bank : 0 ≤ mass m*(100000000*K/n) := by positivity
  have bp := mul_le_mul_of_nonneg_right unitprice bank
  have eq := congrArg (fun v : ℝ => mass m*v*log 2) zz
  by_cases gap : D-r < 200000000 <;> simp only [gap,if_true,if_false] at alt ⊢
  all_goals dsimp only [E] at epay ⊢; simp only [div_eq_mul_inv] at agg alt epay bp ⊢; linarith only [agg,alt,eq,epay,bp]

end LowerNearRow
