import ClosureSystems.SingletonEvents

/-! The random-cut average inside the full bridge bound. The exceptional
empty-past term is only present when the unique label reaches the endpoint. -/
open Finset ChainModel StoppedDyadCharge AcquiredPointLift ChangingWitnesses
open RawBridgeVariance PivotPool PivotCut PsiSplit CutVarianceCases BadPivotFuture
open scoped Classical
namespace AveragedGapLevel
variable {α : Type*} [Fintype α] [DecidableEq α]

def good (C : Family α) (lab : Finset α → Option α) (b H : ℕ) (v : Finset α) :=
  ¬bad C b H v ∧ #(W C lab v)=1

noncomputable def singletonCost (C : Family α) (lab : Finset α → Option α) (x : Finset α → α)
    (b H : ℕ) (v w : Finset α) :=
  if good C lab b H v ∧ x v ∈ w then hP C b v + eP C lab b v +
    pJ (F C lab (x v) \ clean (F C lab (x v)) v) b 0 v else 0

theorem by_site (C : Family α) (lab : Finset α → Option α) (x : Finset α → α)
    (hx : ∀ v, #(W C lab v)=1 → W C lab v={x v})
    {b H R : ℕ} (Js : Finset ℕ) (hne : Js.Nonempty) (hR : R ≤ b) (hJ : Js⊆Icc 1 R)
    {v w : Finset α} (hv : #v=b) {K : ℝ} (hK : 0 ≤ K) :
    (∑ J ∈ Js, charge C lab b J K v w)/(#Js:ℝ) ≤ 
      (K+1)*g C lab v +
      K*((R+#Js:ℝ)/#Js+1)*singletonCost C lab x b H v w +
      K*(if bad C b H v then (∑ J ∈ Js, sumVar C lab b J v w)/(#Js:ℝ) else 0) := by
  have num : (0:ℝ) < #Js := by exact_mod_cast hne.card_pos
  let avg := (∑ J ∈ Js, sumVar C lab b J v w)/(#Js:ℝ)
  have eq : (∑ J ∈ Js, charge C lab b J K v w)/(#Js:ℝ)=K*avg+g C lab v := by
    simp only [charge,sumVar,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,avg]
    field_simp
  rw [eq]
  have ng := g_nonneg C lab v
  by_cases hb : bad C b H v
  · simp [singletonCost,good,hb,avg] at *
    nlinarith [mul_nonneg hK ng]
  · simp only [hb,↓reduceIte,mul_zero,add_zero]
    by_cases hs : #(W C lab v)=1
    · have hg : g C lab v=0 := by simp [g,hs]
      have one := CutVarianceCases.singleton C lab hv (hx v hs) (w := w) hR Js hJ hne
      by_cases inc : x v ∈ w
      · simp only [inc,↓reduceIte] at one
        rw [hg,mul_zero,zero_add,add_zero]
        simp only [singletonCost,good,hb,not_false_eq_true,hs,inc,and_self,↓reduceIte]
        have h0 : 0 ≤ hP C b v := by unfold hP; positivity
        have e0 : 0 ≤ eP C lab b v := by unfold eP; positivity
        have z0 := pJ_nonneg (F C lab (x v) \ clean (F C lab (x v)) v) b 0 v
        rw [mul_assoc]; apply mul_le_mul_of_nonneg_left _ hK
        apply one.trans; linarith
      · simp only [inc,↓reduceIte] at one
        simp [singletonCost,hg,inc]
        exact mul_nonpos_of_nonneg_of_nonpos hK one
    · have hgeneral : avg ≤ g C lab v := by
        have card : (#(W C lab v):ℝ)=g C lab v := by
          unfold g; split_ifs with h
          · rfl
          · have z : #(W C lab v)=0 := by omega
            simp [z]
        rw [← card]
        unfold avg; rw [div_le_iff₀ num]
        have u := sum_le_sum (s := Js) (fun J _ => universal C lab b J v w)
        simpa only [sum_const,nsmul_eq_mul,mul_comm] using u
      simp [singletonCost,good,hs]
      nlinarith [mul_le_mul_of_nonneg_left hgeneral hK]

theorem average_bound {β : Type*} [DecidableEq β] (S : Finset β) (Js : Finset ℕ) (ne : Js.Nonempty)
    (cost : ℕ → β → ℝ) (pay : β → ℝ) {P A c : ℝ} (hc : 0 ≤ c)
    (each : ∀ J ∈ Js, P ≤ A+c*∑ i ∈ S, cost J i)
    (site : ∀ i ∈ S, (∑ J ∈ Js, cost J i)/(#Js:ℝ) ≤ pay i) : P ≤ A+c*∑ i ∈ S, pay i := by
  have num : (0:ℝ) < #Js := by exact_mod_cast ne.card_pos
  have total := sum_le_sum each
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at total
  rw [sum_comm (s := Js) (t := S)] at total
  have price := sum_le_sum (s := S) (fun i hi => (div_le_iff₀ num).mp (site i hi))
  rw [← sum_mul] at price
  apply le_of_mul_le_mul_left (a := (#Js:ℝ)) _ num
  nlinarith [mul_le_mul_of_nonneg_left price hc]

theorem level (C : Family α) (lab : Finset α → Option α) (name x : Finset α → α)
    (hn : ∀ u ∈ C, lab u=some (name u) ∧ name u ∉ u)
    (hx : ∀ v, #(W C lab v)=1 → W C lab v={x v}) {lo a₀ b s t R H : ℕ}
    (ht : t ≤ Fintype.card α) (hbt : b < t) (hd : 3 ≤ t-b) (hs : 1 ≤ s) (hRa : R+a₀ ≤ b)
    (half : t-lo ≤ 2*(t-b)) (Js : Finset ℕ) (hJs : Js⊆Icc s R) (hne : Js.Nonempty)
    {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε) :
    let K := (((t-b-1+s:ℕ):ℝ)/(s:ℝ))
    count (fun τ => pre τ t ∈ C ∧ ∃ a ∈ Icc lo a₀, pre τ a ∈ C) ≤ 
      2*(8*(((t-b:ℕ):ℝ)/(t:ℝ))+ε*μ)*count (fun τ => pre τ t ∈ C) +
      count (fun τ => pre τ t ∈ C ∧ SoftEndpointBridge.missed C name lo a₀ t (pre τ)) +
      (2*(16/(ε*μ)))*(∑ τ ∈ univ.filter (fun τ : Ordering α => pre τ t ∈ C),
        ((K+1)*g C lab (pre τ b) + K*((R+#Js:ℝ)/#Js+1)*singletonCost C lab x b H (pre τ b) (pre τ t) +
        K*(if bad C b H (pre τ b) then (∑ J ∈ Js, sumVar C lab b J (pre τ b) (pre τ t))/(#Js:ℝ) else 0))) := by
  dsimp only
  apply average_bound _ Js hne (fun J τ => charge C lab b J (((t-b-1+s:ℕ):ℝ)/(s:ℝ)) (pre τ b) (pre τ t)) _ (by positivity)
  · intro J hJ
    obtain ⟨low,upp⟩ := mem_Icc.mp (hJs hJ)
    have bd := RawGapLevel.level C lab name hn ht hbt hd hs low (by omega : J+a₀ ≤ b) half hμ hε
    linarith
  · intro τ _
    exact by_site C lab x hx Js hne (by omega) (fun J hJ => by
      obtain ⟨low,high⟩ := mem_Icc.mp (hJs hJ); exact mem_Icc.mpr ⟨by omega,high⟩)
      (card_pre τ (hbt.le.trans ht)) (by positivity)

end AveragedGapLevel
