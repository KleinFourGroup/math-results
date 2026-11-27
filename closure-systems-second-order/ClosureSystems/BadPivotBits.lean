import ClosureSystems.BadPivotFuture

/-! # A bad-pivot cut bit forces a distant omission from a visited source

At a pivot with many future hits, fix a visited source at least s ranks
earlier whose label remains outside the pivot. An independent future can
pay its past mass using a hit on that source's actual mid-distance list.
This bounds every positive past bit for J≥s, before the endpoint is exposed.
-/
open Finset ChainModel StoppedDyadCharge AcquiredPointLift ChangingWitnesses BadPivotFuture
open scoped Classical
namespace BadPivotBits
variable {α : Type*} [Fintype α] [DecidableEq α]

def atBad (C : Family α) (u : Finset α) (x : α) (b H : ℕ) (τ : Ordering α) : Prop :=
  pre τ #u=u ∧ x ∉ pre τ b ∧ bad C b H (pre τ b)

lemma at_source (C : Family α) (lab : Finset α → Option α) {u : Finset α} {x : α}
    (hx : lab u=some x) {b H : ℕ} (hsep : #u+1 ≤ b) (hb : b<H) (hH : H ≤ Fintype.card α)
    (hroom : 6*(H-b) ≤ Fintype.card α-b) {D : ℝ} (hD : 0<D)
    (hchoose : ∀ t ∈ Ioc b H, D ≤ ((Fintype.card α-#u).choose (t-#u):ℝ)) :
    count (atBad C u x b H) ≤ 3*(#(PoolChain.midExc C lab u):ℝ) *
      (count (fun τ => pre τ #u=u)/D) := by
  let V := (powersetCard b (univ : Finset α)).filter (fun v => x ∉ v ∧ bad C b H v)
  have hV (τ : Ordering α) : pre τ b ∈ V ↔ x ∉ pre τ b ∧ bad C b H (pre τ b) := by
    simp [V,card_pre τ (hb.le.trans hH)]
  let P (f : Path α) := f #u=u
  let Q (f : Path α) := hit C b H f ∧ x ∉ f H
  have pay := BadPivotFuture.conditional V P Q (b := b)
    (fun f g e => by dsimp [P]; rw [e #u (by omega)]) (omit_future C hb.le x)
    (fun v hv => (mem_powersetCard.mp (mem_filter.mp hv).1).2) (fun v hv =>
      hit_omit (mem_powersetCard.mp (mem_filter.mp hv).1).2 (mem_filter.mp hv).2.1 hb hH hroom (mem_filter.mp hv).2.2)
  let E := PoolChain.midExc C lab u
  have hs := StoppedExceptions.list_bound E (fun _ => True) (u := u) rfl (fun _ _ _ => Iff.rfl)
    (Ioc b H) (fun t ht => ⟨by have := (mem_Ioc.mp ht).1; omega,(mem_Ioc.mp ht).2.trans hH⟩) hD hchoose
  simp only [true_and, and_true] at hs
  have cover : count (fun τ => pre τ b ∈ V ∧ P (pre τ) ∧ Q (pre τ)) ≤
      ∑ t ∈ Ioc b H, count (fun τ => pre τ #u=u ∧ pre τ t ∈ E) := by
    have c := StoppedEndpointCover.count_le_sum (Ioc b H)
      (fun τ => pre τ b ∈ V ∧ P (pre τ) ∧ Q (pre τ)) (fun _ => False)
      (fun t τ => pre τ #u=u ∧ pre τ t ∈ E) (by
        intro τ h
        obtain ⟨_,hp,⟨i,hi,hit'⟩,hmiss⟩ := h
        have preU : pre τ #u=u := hp
        have hiH := (mem_Ioc.mp hi).2
        have hti := card_pre τ (hiH.trans hH)
        have sub : u ⊆ pre τ i := preU ▸ PoolChain.pre_mono τ (by have := (mem_Ioc.mp hi).1; omega)
        have size : #u+2 ≤ #(pre τ i) := by have := (mem_Ioc.mp hi).1; omega
        refine Or.inr ⟨i,hi,preU,?_⟩
        simp only [E,PoolChain.midExc,PoolChain.exc,mem_filter]
        refine ⟨⟨hit',ssubset_of_subset_of_ne sub (by intro eq; rw [eq] at size; omega),?_⟩,size⟩
        intro y hy hin
        have heq := Option.some.inj (hx.symm.trans hy)
        subst y
        exact hmiss (PoolChain.pre_mono τ hiH hin))
    simpa [show count (fun _ : Ordering α => False)=0 by simp [count]] using c
  rw [count_congr (atBad C u x b H) (fun τ => pre τ b ∈ V ∧ P (pre τ)) (fun τ => by
    rw [hV τ]; exact ⟨fun h => ⟨⟨h.2.1,h.2.2⟩,h.1⟩,fun h => ⟨h.2,h.1⟩⟩)]
  linarith [pay,cover.trans hs]

def positive (C : Family α) (lab : Finset α → Option α) (b H J : ℕ) (τ : Ordering α) : Prop :=
  bad C b H (pre τ b) ∧ ∃ x ∉ pre τ b, PivotCut.bit (PivotPool.F C lab x) b J (pre τ) = 1

theorem positive_bound (C : Family α) (lab : Finset α → Option α) (name : Finset α → α)
    (hname : ∀ u ∈ C, lab u=some (name u)) {b H J s F : ℕ}
    (hs : 1 ≤ s) (hJ : s ≤ J) (hb : b<H) (hH : H ≤ Fintype.card α)
    (room : 6*(H-b) ≤ Fintype.card α-b) {D : ℝ} (hD : 0<D)
    (choose : ∀ u ∈ C, #u+s ≤ b → ∀ t ∈ Ioc b H, D ≤ ((Fintype.card α-#u).choose (t-#u):ℝ))
    (hF : ∀ u ∈ C, #(PoolChain.midExc C lab u) ≤ F) :
    count (positive C lab b H J) ≤ (3*(F:ℝ)/D) * ∑ u ∈ C, count (fun τ => pre τ #u=u) := by
  let U := C.filter (fun u => #u+s ≤ b)
  have c := StoppedEndpointCover.count_le_sum U (positive C lab b H J) (fun _ => False)
    (fun u => atBad C u (name u) b H) (by
      intro τ h
      obtain ⟨hbad,x,hx,bit⟩ := h
      simp only [PivotCut.bit,ite_eq_left_iff,zero_ne_one,imp_false,not_not] at bit
      obtain ⟨j,hj,hsrc⟩ := bit
      obtain ⟨hc,hlab⟩ := mem_filter.mp hsrc
      have hu := card_pre τ (i := b-j) (by omega : b-j ≤ Fintype.card α)
      have heq := Option.some.inj ((hname _ hc).symm.trans hlab)
      exact Or.inr ⟨pre τ (b-j),mem_filter.mpr ⟨hc,by have := mem_Icc.mp hj; omega⟩,
        by rw [hu],heq ▸ hx,hbad⟩)
  rw [show count (fun _ : Ordering α => False)=0 by simp [count],zero_add] at c
  apply c.trans
  calc
    _ ≤ ∑ u ∈ U, (3*(F:ℝ)/D)*count (fun τ => pre τ #u=u) := by
      apply sum_le_sum
      intro u hu
      obtain ⟨hc,hsep⟩ := mem_filter.mp hu
      apply (at_source C lab (hname u hc) (by omega) hb hH room hD (choose u hc hsep)).trans
      rw [show 3*(F:ℝ)/D*count (fun τ => pre τ #u=u) = 3*(F:ℝ)*(count (fun τ => pre τ #u=u)/D) by ring]
      gcongr
      · unfold count; positivity
      · exact hF u hc
    _ ≤ _ := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum_of_subset_of_nonneg (filter_subset ..)
      intro u _ _; unfold count; positivity

/-- A uniform tail for the paper's bad-pivot contribution. Summing even m³
copies, from cutoffs, labels or endpoint weights, is still O(1/m). -/
theorem band (C : Family α) (lab : Finset α → Option α) (name : Finset α → α)
    (hname : ∀ u ∈ C, lab u=some (name u)) {k L b J F : ℕ}
    (heven : Fintype.card α=2*k) (hm : 1024 ≤ Fintype.card α) (hsq : L^2 ≤ Fintype.card α)
    (ranks : ∀ u ∈ C, k ≤ #u ∧ #u ≤ k+L) (hlo : k ≤ b) (hb : b<k+L) (hJ : 16 ≤ J)
    (hF : ∀ u ∈ C, #(PoolChain.midExc C lab u) ≤ F) (hf : F ≤ (Fintype.card α)^2)
    (ret : Returns C 0 (k+L) (1/2)) :
    count (positive C lab b (k+L) J) / ((Fintype.card α).factorial:ℝ) ≤
      6/(Fintype.card α:ℝ)^4 := by
  let m := Fintype.card α
  have small : 32*L ≤ Fintype.card α := by
    by_cases h : 32 ≤ L
    · nlinarith [Nat.mul_le_mul_right L h]
    · omega
  have hH : k+L ≤ Fintype.card α := by omega
  let D := (m-(k+L)).choose 16
  have tail : m^6 ≤ D := VarianceBandConstants.tail hm (by dsimp [m]; omega)
  have mpos : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by dsimp [m]; omega)
  have hD : 0<(D:ℝ) := (pow_pos mpos 6).trans_le (by exact_mod_cast tail)
  have bound := positive_bound C lab name hname (s := 16) (by decide) hJ hb hH
    (by omega) hD (fun u hu hsep t ht => by
      have hh := (mem_Ioc.mp ht).2
      have rk := ranks u hu
      exact_mod_cast StoppedExceptions.choose_tail (l := 16) (by have := (mem_Ioc.mp ht).1; omega : #u+16≤t)
        hh (by dsimp [m]; omega : 2*(k+L-#u) ≤ m-#u)) hF
  have visits := VarianceSourceSum.site_mass C hH (fun u hu => (ranks u hu).2) (by norm_num : (1/2:ℝ)<1) ret
  have fmass : (0:ℝ) < (m.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [div_le_iff₀ fmass]
  apply bound.trans
  refine (mul_le_mul_of_nonneg_left visits (by positivity)).trans ?_
  have coeff : 6*(F:ℝ)/(D:ℝ) ≤ 6/(m:ℝ)^4 := by
    rw [div_le_div_iff₀ hD (pow_pos mpos 4)]
    have hf' : (F:ℝ) ≤ (m:ℝ)^2 := by exact_mod_cast hf
    have ht' : (m:ℝ)^6 ≤ (D:ℝ) := by exact_mod_cast tail
    nlinarith [mul_le_mul_of_nonneg_right hf' (pow_nonneg mpos.le 4)]
  calc
    _ = (6*(F:ℝ)/(D:ℝ))*(m.factorial:ℝ) := by dsimp [m]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right coeff fmass.le

end BadPivotBits
