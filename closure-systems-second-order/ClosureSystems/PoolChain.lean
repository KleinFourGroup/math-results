import ClosureSystems.ChainModel
import ClosureSystems.ChainEdgeTransfer

/-!
# A pool on the chain model: the restart lemma (notes/one_log_blueprint.md, C2)

A pool is a family `C` of sites with a label `lab u : Option α` for each site (`none` is a label outside
the ground, which is never acquired). An *exception* of `u` is a live strict superset omitting the label;
`badUp` are the exceptions at distance one and `midExc` those at distance at least two.

* `restart_prob`: from a site `u` of size `a`, the chance (on the uniform chain model, given `X_a = u`)
  of a later live site of size at most `H` is at most
      r = (H - a)/(m - a) + #badUp/(m - a) + #midExc/C(m - a, 2),
  provided `2 (H - a) ≤ m - a`. A later live site either contains the label, which must be acquired by
  height `H`, or is an exception: one of the bad upper neighbours, visited with chance `1/(m - a)`, or a
  mid exception, visited with chance `1/C(m - a, j) ≤ 1/C(m - a, 2)`.
* `mean_visits`: if this chance is at most `r < 1` at every site of the pool on heights `lo..H`, the
  expected number of live heights is at most `1/(1 - r)`. This instantiates the abstract
  `ChainEdgeTransfer.restart_bound` on the chain model.

In the pool of the one-log proof, `#badUp ≤ D₁ + 1`, `#midExc ≤ D₂` and `H - a ≤ L`, so
`r ≤ 2L/m + 2(D₁+1)/m + 8D₂/m² ≤ 4c + o(1)` (blueprint C2).
-/

open Finset
open scoped Nat

namespace PoolChain

open ChainModel

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Exceptions of `u`: live strict supersets omitting its label. -/
def exc (C : Finset (Finset α)) (lab : Finset α → Option α) (u : Finset α) : Finset (Finset α) :=
  C.filter (fun q => u ⊂ q ∧ ∀ y, lab u = some y → y ∉ q)

/-- Bad upper neighbours: exceptions at distance one. -/
def badUp (C : Finset (Finset α)) (lab : Finset α → Option α) (u : Finset α) :
    Finset (Finset α) :=
  (exc C lab u).filter (fun q => #q = #u + 1)

/-- Mid exceptions: exceptions at distance at least two. -/
def midExc (C : Finset (Finset α)) (lab : Finset α → Option α) (u : Finset α) :
    Finset (Finset α) :=
  (exc C lab u).filter (fun q => #u + 2 ≤ #q)

lemma pre_mono (τ : α ≃ Fin (Fintype.card α)) {i j : ℕ} (hij : i ≤ j) : pre τ i ⊆ pre τ j := by
  intro x hx; rw [mem_pre] at hx ⊢; omega

lemma choose_two_le {n j : ℕ} (h2 : 2 ≤ j) (hj : j ≤ n / 2) : n.choose 2 ≤ n.choose j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_or_ge j 2 with h | h
    · rw [show j + 1 = 2 by omega]
    · exact le_trans (ih h (by omega)) (Nat.choose_le_succ_of_lt_half_left (by omega))

/-- **The restart probability (C2).** Counting form of
`P(some live X_i, a < i ≤ H | X_a = u) ≤ (H-a)/(m-a) + #badUp/(m-a) + #midExc/C(m-a,2)`. -/
theorem restart_prob (C : Finset (Finset α)) (lab : Finset α → Option α) {u : Finset α} {a H : ℕ}
    (hu : #u = a) (hlab : ∀ y, lab u = some y → y ∉ u) (haH : a < H) (hH : H ≤ Fintype.card α)
    (hm : a + 2 ≤ Fintype.card α) (hhalf : 2 * (H - a) ≤ Fintype.card α - a) :
    (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
        pre τ a = u ∧ ∃ i ∈ Ioc a H, pre τ i ∈ C)) : ℝ) ≤
      (((H - a : ℕ) : ℝ) / ((Fintype.card α - a : ℕ) : ℝ) +
        (#(badUp C lab u) : ℝ) / ((Fintype.card α - a : ℕ) : ℝ) +
        (#(midExc C lab u) : ℝ) / (((Fintype.card α - a).choose 2 : ℕ) : ℝ)) *
      #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a = u)) := by
  obtain ⟨S, hS⟩ : ∃ S : Finset (α ≃ Fin (Fintype.card α)),
      S = univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a = u) := ⟨_, rfl⟩
  rw [← hS]
  -- the three covering events
  obtain ⟨E1, hE1def⟩ : ∃ E1 : Finset (α ≃ Fin (Fintype.card α)), E1 = (match lab u with
    | some y => univ.filter (fun τ => pre τ a = u ∧ insert y u ⊆ pre τ H)
    | none => ∅) := ⟨_, rfl⟩
  obtain ⟨T, hTdef⟩ : ∃ T : Finset α → Finset (α ≃ Fin (Fintype.card α)),
      T = fun q => univ.filter (fun τ => pre τ a = u ∧ pre τ #q = q) := ⟨_, rfl⟩
  have hcover : univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
      pre τ a = u ∧ ∃ i ∈ Ioc a H, pre τ i ∈ C) ⊆
      E1 ∪ (badUp C lab u).biUnion T ∪
        ((midExc C lab u).filter (fun q => #q ≤ H)).biUnion T := by
    intro τ hτ
    simp only [mem_filter, mem_univ, true_and, mem_Ioc] at hτ
    obtain ⟨hpre, i, ⟨hai, hiH⟩, hiC⟩ := hτ
    have hsub : u ⊆ pre τ i := hpre ▸ pre_mono τ hai.le
    have hcard : #(pre τ i) = i := card_pre τ (le_trans hiH hH)
    have hss : u ⊂ pre τ i := by
      rw [ssubset_iff_subset_ne]; refine ⟨hsub, fun h => ?_⟩
      rw [← h, hu] at hcard; omega
    by_cases hlabel : ∃ y, lab u = some y ∧ y ∈ pre τ i
    · obtain ⟨y, hy, hyq⟩ := hlabel
      apply mem_union_left; apply mem_union_left
      rw [hE1def]
      simp only [hy, mem_filter, mem_univ, true_and]
      refine ⟨hpre, ?_⟩
      intro z hz
      rw [mem_insert] at hz
      rcases hz with rfl | hz
      · exact pre_mono τ hiH hyq
      · exact pre_mono τ hiH (hsub hz)
    · push_neg at hlabel
      have hexc : pre τ i ∈ exc C lab u := by
        simp only [exc, mem_filter]; exact ⟨hiC, hss, hlabel⟩
      rcases Nat.lt_or_ge i (a + 2) with h1 | h2
      · apply mem_union_left; apply mem_union_right
        rw [mem_biUnion]
        refine ⟨pre τ i, ?_, ?_⟩
        · simp only [badUp, mem_filter]; exact ⟨hexc, by omega⟩
        · rw [hTdef]; simp only [mem_filter, mem_univ, true_and]; exact ⟨hpre, by rw [hcard]⟩
      · apply mem_union_right
        rw [mem_biUnion]
        refine ⟨pre τ i, ?_, ?_⟩
        · simp only [midExc, mem_filter]; exact ⟨⟨hexc, by omega⟩, by omega⟩
        · rw [hTdef]; simp only [mem_filter, mem_univ, true_and]; exact ⟨hpre, by rw [hcard]⟩
  have hma : (0:ℝ) < ((Fintype.card α - a : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < Fintype.card α - a by omega)
  have hC2 : (0:ℝ) < (((Fintype.card α - a).choose 2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  -- the label event
  have hE1 : (#E1 : ℝ) ≤ ((H - a : ℕ) : ℝ) / ((Fintype.card α - a : ℕ) : ℝ) * #S := by
    rcases hl : lab u with _ | y
    · rw [hE1def]; simp only [hl, card_empty, Nat.cast_zero]; positivity
    · have hyu : y ∉ u := hlab y hl
      have hsp := superset_prob (subset_insert y u) hu (card_insert_of_notMem hyu) (by omega) hH
      rw [show #u + 1 - a = 1 by omega, Nat.descFactorial_one, Nat.descFactorial_one] at hsp
      have hsp' : (#E1 : ℝ) * ((Fintype.card α - a : ℕ) : ℝ) = #S * ((H - a : ℕ) : ℝ) := by
        rw [hE1def, hS]; simp only [hl]; exact_mod_cast hsp
      rw [div_mul_eq_mul_div, le_div_iff₀ hma]; linarith
  -- a single site at distance one or more
  have hT : ∀ q : Finset α, u ⊆ q →
      (#(T q) : ℝ) * (((Fintype.card α - a).choose (#q - a) : ℕ) : ℝ) = #S := by
    intro q huq
    have := transition huq hu rfl
    rw [hTdef, hS]; exact_mod_cast this
  have hbad : ∀ q ∈ badUp C lab u, (#(T q) : ℝ) = #S / ((Fintype.card α - a : ℕ) : ℝ) := by
    intro q hq
    simp only [badUp, exc, mem_filter] at hq
    have h := hT q hq.1.2.1.1
    rw [hq.2, hu, show a + 1 - a = 1 by omega, Nat.choose_one_right] at h
    rw [eq_div_iff hma.ne']; exact h
  have hmid : ∀ q ∈ (midExc C lab u).filter (fun q => #q ≤ H),
      (#(T q) : ℝ) ≤ #S / (((Fintype.card α - a).choose 2 : ℕ) : ℝ) := by
    intro q hq
    simp only [midExc, exc, mem_filter] at hq
    have h := hT q hq.1.1.2.1.1
    have hle : (((Fintype.card α - a).choose 2 : ℕ) : ℝ) ≤
        (((Fintype.card α - a).choose (#q - a) : ℕ) : ℝ) := by
      exact_mod_cast choose_two_le (by omega) (by omega)
    rw [le_div_iff₀ hC2]
    calc (#(T q) : ℝ) * (((Fintype.card α - a).choose 2 : ℕ) : ℝ)
        ≤ (#(T q) : ℝ) * (((Fintype.card α - a).choose (#q - a) : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)
      _ = #S := h
  have hbadsum : ∑ q ∈ badUp C lab u, (#(T q) : ℝ) =
      (#(badUp C lab u) : ℝ) * (#S / ((Fintype.card α - a : ℕ) : ℝ)) := by
    rw [sum_congr rfl hbad, sum_const, nsmul_eq_mul]
  have hmidsum : ∑ q ∈ (midExc C lab u).filter (fun q => #q ≤ H), (#(T q) : ℝ) ≤
      (#(midExc C lab u) : ℝ) * (#S / (((Fintype.card α - a).choose 2 : ℕ) : ℝ)) := by
    calc ∑ q ∈ (midExc C lab u).filter (fun q => #q ≤ H), (#(T q) : ℝ)
        ≤ ∑ q ∈ (midExc C lab u).filter (fun q => #q ≤ H),
            #S / (((Fintype.card α - a).choose 2 : ℕ) : ℝ) := sum_le_sum hmid
      _ = (#((midExc C lab u).filter (fun q => #q ≤ H)) : ℝ) *
            (#S / (((Fintype.card α - a).choose 2 : ℕ) : ℝ)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (#(midExc C lab u) : ℝ) * (#S / (((Fintype.card α - a).choose 2 : ℕ) : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast card_filter_le _ _
  have hunion : #(E1 ∪ (badUp C lab u).biUnion T ∪
      ((midExc C lab u).filter (fun q => #q ≤ H)).biUnion T) ≤
      #E1 + ∑ q ∈ badUp C lab u, #(T q) +
        ∑ q ∈ (midExc C lab u).filter (fun q => #q ≤ H), #(T q) := by
    have h1 := card_union_le (E1 ∪ (badUp C lab u).biUnion T)
      (((midExc C lab u).filter (fun q => #q ≤ H)).biUnion T)
    have h2 := card_union_le E1 ((badUp C lab u).biUnion T)
    have h3 := card_biUnion_le (s := badUp C lab u) (t := T)
    have h4 := card_biUnion_le (s := (midExc C lab u).filter (fun q => #q ≤ H)) (t := T)
    omega
  have hcov := card_le_card hcover
  have hfin : (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
      pre τ a = u ∧ ∃ i ∈ Ioc a H, pre τ i ∈ C)) : ℝ) ≤
      (#E1 : ℝ) + ∑ q ∈ badUp C lab u, (#(T q) : ℝ) +
        ∑ q ∈ (midExc C lab u).filter (fun q => #q ≤ H), (#(T q) : ℝ) := by
    exact_mod_cast le_trans hcov hunion
  rw [hbadsum] at hfin
  have : (((H - a : ℕ) : ℝ) / ((Fintype.card α - a : ℕ) : ℝ) +
      (#(badUp C lab u) : ℝ) / ((Fintype.card α - a : ℕ) : ℝ) +
      (#(midExc C lab u) : ℝ) / (((Fintype.card α - a).choose 2 : ℕ) : ℝ)) * #S =
      ((H - a : ℕ) : ℝ) / ((Fintype.card α - a : ℕ) : ℝ) * #S +
      (#(badUp C lab u) : ℝ) * (#S / ((Fintype.card α - a : ℕ) : ℝ)) +
      (#(midExc C lab u) : ℝ) * (#S / (((Fintype.card α - a).choose 2 : ℕ) : ℝ)) := by ring
  rw [this]
  linarith [hE1, hmidsum]

/-- **Mean number of live heights (C2(a)).** If from every site of the pool on heights `lo..H` the
chance of a later live site by height `H` is at most `r < 1`, then
`Σ_{t=lo}^{H} P(X_t ∈ C) ≤ 1/(1-r)`. -/
theorem mean_visits (C : Finset (Finset α)) {lo H : ℕ} (hH : H ≤ Fintype.card α) {r : ℝ}
    (hr : r < 1)
    (hret : ∀ u ∈ C, lo ≤ #u → #u ≤ H →
      (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
          pre τ #u = u ∧ ∃ i ∈ Ioc #u H, pre τ i ∈ C)) : ℝ) ≤
        r * #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ #u = u))) :
    ∑ t ∈ Icc lo H, (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t ∈ C)) : ℝ) /
      ((Fintype.card α)! : ℝ) ≤ 1 / (1 - r) := by
  have hfact : (0:ℝ) < ((Fintype.card α)! : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hvm : ∀ (V : (α ≃ Fin (Fintype.card α)) → Finset ℕ) (t : ℕ),
      ChainEdgeTransfer.visitMass univ (fun _ => 1 / ((Fintype.card α)! : ℝ)) V t =
        (#(univ.filter (fun τ => t ∈ V τ)) : ℝ) / ((Fintype.card α)! : ℝ) := by
    intro V t
    unfold ChainEdgeTransfer.visitMass
    rw [← sum_filter, sum_const, nsmul_eq_mul]; ring
  have hone : ∑ p ∈ (univ : Finset (α ≃ Fin (Fintype.card α))),
      (fun _ => 1 / ((Fintype.card α)! : ℝ)) p ≤ 1 := by
    rw [sum_const, card_univ, card_orderings, nsmul_eq_mul]
    rw [mul_one_div, div_self hfact.ne']
  have hreturn : ∀ t ∈ Icc lo H,
      ChainEdgeTransfer.visitMass univ (fun _ => 1 / ((Fintype.card α)! : ℝ))
        (fun τ => ChainEdgeTransfer.followed ((Icc lo H).filter (fun i => pre τ i ∈ C))) t ≤
      r * ChainEdgeTransfer.visitMass univ (fun _ => 1 / ((Fintype.card α)! : ℝ))
        (fun τ => (Icc lo H).filter (fun i => pre τ i ∈ C)) t := by
    intro t ht
    rw [hvm, hvm, mul_div_assoc']
    apply div_le_div_of_nonneg_right _ hfact.le
    have htH : t ≤ H := (mem_Icc.mp ht).2
    have hlot : lo ≤ t := (mem_Icc.mp ht).1
    have hA : univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
        t ∈ ChainEdgeTransfer.followed ((Icc lo H).filter (fun i => pre τ i ∈ C))) =
        univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
          pre τ t ∈ C ∧ ∃ j ∈ Ioc t H, pre τ j ∈ C) := by
      apply filter_congr; intro τ _
      simp only [ChainEdgeTransfer.followed, mem_filter, mem_Icc, mem_Ioc]
      constructor
      · rintro ⟨⟨_, h1⟩, j, ⟨⟨_, hj⟩, hjC⟩, htj⟩; exact ⟨h1, j, ⟨htj, hj⟩, hjC⟩
      · rintro ⟨h1, j, ⟨htj, hj⟩, hjC⟩
        exact ⟨⟨⟨hlot, htH⟩, h1⟩, j, ⟨⟨by omega, hj⟩, hjC⟩, htj⟩
    have hB : univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
        t ∈ (Icc lo H).filter (fun i => pre τ i ∈ C)) =
        univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t ∈ C) := by
      apply filter_congr; intro τ _
      simp only [mem_filter, mem_Icc]
      constructor
      · rintro ⟨_, h⟩; exact h
      · intro h; exact ⟨⟨hlot, htH⟩, h⟩
    rw [hA, hB]
    have hmaps : ∀ (P : (α ≃ Fin (Fintype.card α)) → Prop) [DecidablePred P],
        ∀ τ ∈ univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t ∈ C ∧ P τ),
          pre τ t ∈ C.filter (fun u => #u = t) := by
      intro P _ τ hτ
      simp only [mem_filter, mem_univ, true_and] at hτ
      simp only [mem_filter]
      exact ⟨hτ.1, card_pre τ (le_trans htH hH)⟩
    have eA := card_eq_sum_card_fiberwise (f := fun τ => pre τ t)
      (t := C.filter (fun u => #u = t))
      (hmaps (fun τ => ∃ j ∈ Ioc t H, pre τ j ∈ C))
    have eB := card_eq_sum_card_fiberwise (f := fun τ => pre τ t)
      (t := C.filter (fun u => #u = t))
      (s := univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t ∈ C))
      (by
        intro τ hτ
        try simp only [mem_coe] at hτ ⊢
        simp only [mem_filter, mem_univ, true_and] at hτ
        simp only [mem_filter]
        exact ⟨hτ, card_pre τ (le_trans htH hH)⟩)
    rw [eA, eB]
    push_cast
    rw [mul_sum]
    apply sum_le_sum
    intro u hu
    simp only [mem_filter] at hu
    have h := hret u hu.1 (by omega) (by omega)
    rw [hu.2] at h
    have fA : (univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
        pre τ t ∈ C ∧ ∃ j ∈ Ioc t H, pre τ j ∈ C)).filter (fun τ => pre τ t = u) =
        univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
          pre τ t = u ∧ ∃ i ∈ Ioc t H, pre τ i ∈ C) := by
      rw [filter_filter]; apply filter_congr; intro τ _
      constructor
      · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
      · rintro ⟨h3, h2⟩; exact ⟨⟨h3 ▸ hu.1, h2⟩, h3⟩
    have fB : (univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t ∈ C)).filter
        (fun τ => pre τ t = u) = univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t = u) := by
      rw [filter_filter]; apply filter_congr; intro τ _
      constructor
      · rintro ⟨_, h3⟩; exact h3
      · intro h3; exact ⟨h3 ▸ hu.1, h3⟩
    rw [fA, fB]; exact h
  have key := ChainEdgeTransfer.restart_bound (univ : Finset (α ≃ Fin (Fintype.card α)))
    (fun _ => 1 / ((Fintype.card α)! : ℝ)) (fun τ => (Icc lo H).filter (fun i => pre τ i ∈ C))
    (Icc lo H) r hr (fun _ _ => by positivity) hone (fun τ _ => filter_subset _ _) hreturn
  calc ∑ t ∈ Icc lo H, (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t ∈ C)) : ℝ) /
        ((Fintype.card α)! : ℝ)
      = ∑ t ∈ Icc lo H, ChainEdgeTransfer.visitMass univ (fun _ => 1 / ((Fintype.card α)! : ℝ))
          (fun τ => (Icc lo H).filter (fun i => pre τ i ∈ C)) t := by
        apply sum_congr rfl; intro t ht
        rw [hvm]
        congr 3
        apply filter_congr; intro τ _
        simp only [mem_filter]
        constructor
        · intro h; exact ⟨ht, h⟩
        · rintro ⟨_, h⟩; exact h
    _ ≤ 1 / (1 - r) := key

/-! ## The edge charge (C10) -/

/-- Given `X_a = u` and `S ⊇ u`, the orderings with `X_t ⊇ S` and `X_t ∈ F` number
`#{w ∈ F : S ⊆ w, |w| = t} · a! (t-a)! (m-t)!`. -/
theorem fam_count {a t : ℕ} {u S : Finset α} (F : Finset (Finset α)) (huS : u ⊆ S) (hu : #u = a)
    (hSt : #S ≤ t) (htm : t ≤ Fintype.card α) :
    #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a = u ∧ S ⊆ pre τ t ∧ pre τ t ∈ F)) =
      #((powersetCard t (univ : Finset α)).filter (fun w => S ⊆ w ∧ w ∈ F)) *
        (a ! * (t - a)! * (Fintype.card α - t)!) := by
  rw [card_eq_sum_card_fiberwise (f := fun τ => pre τ t)
    (t := (powersetCard t (univ : Finset α)).filter (fun w => S ⊆ w ∧ w ∈ F))]
  · have hterm : ∀ w ∈ (powersetCard t (univ : Finset α)).filter (fun w => S ⊆ w ∧ w ∈ F),
        #((univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
          pre τ a = u ∧ S ⊆ pre τ t ∧ pre τ t ∈ F)).filter (fun τ => pre τ t = w)) =
          a ! * (t - a)! * (Fintype.card α - t)! := by
      intro w hw
      simp only [mem_filter, mem_powersetCard, subset_univ, true_and] at hw
      rw [filter_filter, ← pair_count (huS.trans hw.2.1) hu hw.1]
      congr 1
      apply filter_congr; intro τ _
      constructor
      · rintro ⟨⟨h1, _, _⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3 ▸ hw.2.1, h3 ▸ hw.2.2⟩, h3⟩
    rw [sum_congr rfl hterm, sum_const, smul_eq_mul]
  · intro τ hτ
    try simp only [mem_coe] at hτ ⊢
    simp only [mem_filter, mem_univ, true_and] at hτ
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
    exact ⟨card_pre τ htm, hτ.2.1, hτ.2.2⟩

/-- **The endpoint restarts at `S` (C10).** Given `X_a = u` and `S ⊇ u` with `|S| = s = a + k`,
`P(X_t ⊇ S, X_t ∈ F | X_a = u) = [(t-a)_k / (m-a)_k] · P(X_t ∈ F | X_s = S)`. -/
theorem superset_restart {a s t : ℕ} {u S : Finset α} (F : Finset (Finset α)) (huS : u ⊆ S)
    (hu : #u = a) (hS : #S = s) (hst : s ≤ t) (htm : t ≤ Fintype.card α) :
    #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a = u ∧ S ⊆ pre τ t ∧ pre τ t ∈ F)) *
        (Fintype.card α - a).descFactorial (s - a) *
        #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ s = S)) =
      #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a = u)) *
        (t - a).descFactorial (s - a) *
        #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ s = S ∧ pre τ t ∈ F)) := by
  have has : a ≤ s := hu ▸ hS ▸ card_le_card huS
  have hS' : #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ s = S ∧ pre τ t ∈ F)) =
      #((powersetCard t (univ : Finset α)).filter (fun w => S ⊆ w ∧ w ∈ F)) *
        (s ! * (t - s)! * (Fintype.card α - t)!) := by
    rw [← fam_count F (Subset.refl S) hS (hS ▸ hst) htm]
    congr 1; apply filter_congr; intro τ _
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, h1 ▸ pre_mono τ hst, h2⟩
    · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
  rw [fam_count F huS hu (hS ▸ hst) htm, level_count hu, level_count hS, hS']
  have h2 := Nat.factorial_mul_descFactorial (n := Fintype.card α - a) (k := s - a) (by omega)
  rw [show Fintype.card α - a - (s - a) = Fintype.card α - s by omega] at h2
  have h3 := Nat.factorial_mul_descFactorial (n := t - a) (k := s - a) (by omega)
  rw [show t - a - (s - a) = t - s by omega] at h3
  calc #((powersetCard t (univ : Finset α)).filter (fun w => S ⊆ w ∧ w ∈ F)) *
        (a ! * (t - a)! * (Fintype.card α - t)!) * (Fintype.card α - a).descFactorial (s - a) *
        (s ! * (Fintype.card α - s)!)
      = #((powersetCard t (univ : Finset α)).filter (fun w => S ⊆ w ∧ w ∈ F)) *
          (a ! * (t - a)! * (Fintype.card α - t)! * s !) *
          ((Fintype.card α - s)! * (Fintype.card α - a).descFactorial (s - a)) := by ring
    _ = #((powersetCard t (univ : Finset α)).filter (fun w => S ⊆ w ∧ w ∈ F)) *
          (a ! * (t - a)! * (Fintype.card α - t)! * s !) * (Fintype.card α - a)! := by rw [h2]
    _ = #((powersetCard t (univ : Finset α)).filter (fun w => S ⊆ w ∧ w ∈ F)) *
          (a ! * (Fintype.card α - t)! * s !) * (Fintype.card α - a)! *
          ((t - s)! * (t - a).descFactorial (s - a)) := by rw [h3]; ring
    _ = _ := by ring

/-- **Mean live count from a fixed site.** If from every site of the pool on heights `lo..H` the chance
of a later live site by height `H` is at most `r < 1`, then for any `S` of size `s ≤ lo`,
`Σ_{t=lo}^{H} P(X_t ∈ C | X_s = S) ≤ 1/(1-r)`, whether or not `S` is live. -/
theorem mean_visits_from (C : Finset (Finset α)) {s lo H : ℕ} {S : Finset α} (hS : #S = s)
    (hslo : s ≤ lo) (hH : H ≤ Fintype.card α) {r : ℝ} (hr : r < 1)
    (hret : ∀ u ∈ C, lo ≤ #u → #u ≤ H →
      (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
          pre τ #u = u ∧ ∃ i ∈ Ioc #u H, pre τ i ∈ C)) : ℝ) ≤
        r * #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ #u = u))) :
    ∑ t ∈ Icc lo H, (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
        pre τ s = S ∧ pre τ t ∈ C)) : ℝ) /
      #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ s = S)) ≤ 1 / (1 - r) := by
  obtain ⟨P, hP⟩ : ∃ P : Finset (α ≃ Fin (Fintype.card α)),
      P = univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ s = S) := ⟨_, rfl⟩
  have hPpos : (0:ℝ) < #P := by
    rw [hP, level_count hS]; exact_mod_cast Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have hvm : ∀ (V : (α ≃ Fin (Fintype.card α)) → Finset ℕ) (t : ℕ),
      ChainEdgeTransfer.visitMass P (fun _ => 1 / (#P : ℝ)) V t =
        (#(P.filter (fun τ => t ∈ V τ)) : ℝ) / #P := by
    intro V t
    unfold ChainEdgeTransfer.visitMass
    rw [← sum_filter, sum_const, nsmul_eq_mul]; ring
  have hone : ∑ p ∈ P, (fun _ => 1 / (#P : ℝ)) p ≤ 1 := by
    rw [sum_const, nsmul_eq_mul, mul_one_div, div_self hPpos.ne']
  have hreturn : ∀ t ∈ Icc lo H,
      ChainEdgeTransfer.visitMass P (fun _ => 1 / (#P : ℝ))
        (fun τ => ChainEdgeTransfer.followed ((Icc lo H).filter (fun i => pre τ i ∈ C))) t ≤
      r * ChainEdgeTransfer.visitMass P (fun _ => 1 / (#P : ℝ))
        (fun τ => (Icc lo H).filter (fun i => pre τ i ∈ C)) t := by
    intro t ht
    rw [hvm, hvm, mul_div_assoc']
    apply div_le_div_of_nonneg_right _ hPpos.le
    have htH : t ≤ H := (mem_Icc.mp ht).2
    have hlot : lo ≤ t := (mem_Icc.mp ht).1
    rw [hP, filter_filter, filter_filter]
    -- decompose by the value of `pre τ t`
    have hmapsA : ∀ τ ∈ univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ s = S ∧
        t ∈ ChainEdgeTransfer.followed ((Icc lo H).filter (fun i => pre τ i ∈ C))),
        pre τ t ∈ C.filter (fun u => #u = t) := by
      intro τ hτ
      rw [mem_filter] at hτ
      have h := hτ.2.2
      simp only [ChainEdgeTransfer.followed, mem_filter] at h
      simp only [mem_filter]
      exact ⟨h.1.2, card_pre τ (le_trans htH hH)⟩
    have hmapsB : ∀ τ ∈ univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ s = S ∧
        t ∈ (Icc lo H).filter (fun i => pre τ i ∈ C)),
        pre τ t ∈ C.filter (fun u => #u = t) := by
      intro τ hτ
      simp only [mem_filter, mem_univ, true_and] at hτ
      simp only [mem_filter]
      exact ⟨hτ.2.2, card_pre τ (le_trans htH hH)⟩
    rw [card_eq_sum_card_fiberwise hmapsA, card_eq_sum_card_fiberwise hmapsB]
    push_cast
    rw [mul_sum]
    apply sum_le_sum
    intro u hu
    simp only [mem_filter] at hu
    have hut : #u = t := hu.2
    have hlevel : (0:ℝ) < #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t = u)) := by
      rw [level_count hut]
      exact_mod_cast Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    have h := hret u hu.1 (by omega) (by omega)
    rw [hut] at h
    -- the Markov property at level t: the condition at level s is a past event
    have hmk := markov (a := t) (v := u) (fun f => f s = S) (fun f => ∃ i ∈ Ioc t H, f i ∈ C)
      (fun f g hfg => by rw [hfg s (by omega)])
      (fun f g hfg => by
        constructor
        · rintro ⟨i, hi, hiC⟩; exact ⟨i, hi, by rw [← hfg i (mem_Ioc.mp hi).1.le]; exact hiC⟩
        · rintro ⟨i, hi, hiC⟩; exact ⟨i, hi, by rw [hfg i (mem_Ioc.mp hi).1.le]; exact hiC⟩)
    have fA : (univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ s = S ∧
        t ∈ ChainEdgeTransfer.followed ((Icc lo H).filter (fun i => pre τ i ∈ C)))).filter
          (fun τ => pre τ t = u) =
        univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
          pre τ t = u ∧ pre τ s = S ∧ ∃ i ∈ Ioc t H, pre τ i ∈ C) := by
      rw [filter_filter]; apply filter_congr; intro τ _
      simp only [ChainEdgeTransfer.followed, mem_filter, mem_Icc, mem_Ioc]
      constructor
      · rintro ⟨⟨h0, ⟨_, h1⟩, j, ⟨⟨_, hj⟩, hjC⟩, htj⟩, h3⟩; exact ⟨h3, h0, j, ⟨htj, hj⟩, hjC⟩
      · rintro ⟨h3, h0, j, ⟨htj, hj⟩, hjC⟩
        exact ⟨⟨h0, ⟨⟨hlot, htH⟩, h3 ▸ hu.1⟩, j, ⟨⟨by omega, hj⟩, hjC⟩, htj⟩, h3⟩
    have fB : (univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ s = S ∧
        t ∈ (Icc lo H).filter (fun i => pre τ i ∈ C))).filter (fun τ => pre τ t = u) =
        univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t = u ∧ pre τ s = S) := by
      rw [filter_filter]; apply filter_congr; intro τ _
      simp only [mem_filter, mem_Icc]
      constructor
      · rintro ⟨⟨h0, _, _⟩, h3⟩; exact ⟨h3, h0⟩
      · rintro ⟨h3, h0⟩; exact ⟨⟨h0, ⟨hlot, htH⟩, h3 ▸ hu.1⟩, h3⟩
    rw [fA, fB]
    have hmk' : (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
        pre τ t = u ∧ pre τ s = S ∧ ∃ i ∈ Ioc t H, pre τ i ∈ C)) : ℝ) *
        #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t = u)) =
        #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t = u ∧ pre τ s = S)) *
        #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
          pre τ t = u ∧ ∃ i ∈ Ioc t H, pre τ i ∈ C)) := by exact_mod_cast hmk
    have hQ : (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
        pre τ t = u ∧ ∃ i ∈ Ioc t H, pre τ i ∈ C)) : ℝ) ≤
        r * #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t = u)) := h
    have hnn : (0:ℝ) ≤ #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
        pre τ t = u ∧ pre τ s = S)) := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left hQ hnn
    rw [← hmk'] at this
    nlinarith
  have key := ChainEdgeTransfer.restart_bound P (fun _ => 1 / (#P : ℝ))
    (fun τ => (Icc lo H).filter (fun i => pre τ i ∈ C))
    (Icc lo H) r hr (fun _ _ => by positivity) hone (fun τ _ => filter_subset _ _) hreturn
  calc ∑ t ∈ Icc lo H, (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
          pre τ s = S ∧ pre τ t ∈ C)) : ℝ) /
        #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ s = S))
      = ∑ t ∈ Icc lo H, ChainEdgeTransfer.visitMass P (fun _ => 1 / (#P : ℝ))
          (fun τ => (Icc lo H).filter (fun i => pre τ i ∈ C)) t := by
        apply sum_congr rfl; intro t ht
        rw [hvm, hP, filter_filter]
        congr 3
        apply filter_congr; intro τ _
        simp only [mem_filter]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, ht, h2⟩
        · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
    _ ≤ 1 / (1 - r) := key

/-- **The edge charge across all heights (C10).** Fix `u` of size `a` and `S ⊇ u` of size
`s = a + k` (for a bad edge, `S = q ∪ {x(u)}` and `k = 2`). If the weights satisfy
`W(t) (t-a)_k / (m-a)_k ≤ cap` on the heights `lo..H` (`s ≤ lo`), and the pool has return chance at
most `r < 1` there, then the total weighted charge
`Σ_t W(t) P(X_t ⊇ S, X_t live | X_a = u) ≤ cap / (1-r)`, with no factor for the number of heights. -/
theorem edge_charge (C : Finset (Finset α)) {a s lo H : ℕ} {u S : Finset α} (huS : u ⊆ S)
    (hu : #u = a) (hS : #S = s) (hslo : s ≤ lo) (hH : H ≤ Fintype.card α)
    (W : ℕ → ℝ) (hW : ∀ t ∈ Icc lo H, 0 ≤ W t) {cap r : ℝ} (hcap0 : 0 ≤ cap) (hr : r < 1)
    (hcap : ∀ t ∈ Icc lo H, W t * (((t - a).descFactorial (s - a) : ℕ) : ℝ) /
      (((Fintype.card α - a).descFactorial (s - a) : ℕ) : ℝ) ≤ cap)
    (hret : ∀ q ∈ C, lo ≤ #q → #q ≤ H →
      (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
          pre τ #q = q ∧ ∃ i ∈ Ioc #q H, pre τ i ∈ C)) : ℝ) ≤
        r * #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ #q = q))) :
    ∑ t ∈ Icc lo H, W t * ((#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
        pre τ a = u ∧ S ⊆ pre τ t ∧ pre τ t ∈ C)) : ℝ) /
        #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a = u))) ≤ cap / (1 - r) := by
  have has : a ≤ s := hu ▸ hS ▸ card_le_card huS
  have hsm : s ≤ Fintype.card α := hS ▸ card_le_univ S
  have hUa : (0:ℝ) < #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a = u)) := by
    rw [level_count hu]; exact_mod_cast Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have hUs : (0:ℝ) < #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ s = S)) := by
    rw [level_count hS]; exact_mod_cast Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have hD : (0:ℝ) < (((Fintype.card α - a).descFactorial (s - a) : ℕ) : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (by omega)
  have hterm : ∀ t ∈ Icc lo H, W t * ((#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
        pre τ a = u ∧ S ⊆ pre τ t ∧ pre τ t ∈ C)) : ℝ) /
        #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a = u))) ≤
      cap * ((#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ s = S ∧ pre τ t ∈ C)) : ℝ) /
        #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ s = S))) := by
    intro t ht
    have htH : t ≤ H := (mem_Icc.mp ht).2
    have hst : s ≤ t := le_trans hslo (mem_Icc.mp ht).1
    have hid := superset_restart C huS hu hS hst (le_trans htH hH)
    have hid' : (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
        pre τ a = u ∧ S ⊆ pre τ t ∧ pre τ t ∈ C)) : ℝ) /
        #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a = u)) =
        ((((t - a).descFactorial (s - a) : ℕ) : ℝ) /
          (((Fintype.card α - a).descFactorial (s - a) : ℕ) : ℝ)) *
        ((#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ s = S ∧ pre τ t ∈ C)) : ℝ) /
          #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ s = S))) := by
      have hc : ((#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
          pre τ a = u ∧ S ⊆ pre τ t ∧ pre τ t ∈ C)) : ℕ) : ℝ) *
          (((Fintype.card α - a).descFactorial (s - a) : ℕ) : ℝ) *
          ((#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ s = S)) : ℕ) : ℝ) =
          ((#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a = u)) : ℕ) : ℝ) *
          (((t - a).descFactorial (s - a) : ℕ) : ℝ) *
          ((#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ s = S ∧ pre τ t ∈ C)) : ℕ) :
            ℝ) := by exact_mod_cast hid
      field_simp
      linarith [hc]
    rw [hid']
    have hdens : (0:ℝ) ≤ (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
        pre τ s = S ∧ pre τ t ∈ C)) : ℝ) /
        #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ s = S)) := by positivity
    have := mul_le_mul_of_nonneg_right (hcap t ht) hdens
    calc W t * (((((t - a).descFactorial (s - a) : ℕ) : ℝ) /
          (((Fintype.card α - a).descFactorial (s - a) : ℕ) : ℝ)) *
          ((#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ s = S ∧ pre τ t ∈ C)) : ℝ) /
            #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ s = S))))
        = W t * (((t - a).descFactorial (s - a) : ℕ) : ℝ) /
            (((Fintype.card α - a).descFactorial (s - a) : ℕ) : ℝ) *
          ((#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ s = S ∧ pre τ t ∈ C)) : ℝ) /
            #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ s = S))) := by ring
      _ ≤ _ := this
  calc _ ≤ ∑ t ∈ Icc lo H, cap * ((#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
          pre τ s = S ∧ pre τ t ∈ C)) : ℝ) /
          #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ s = S))) := sum_le_sum hterm
    _ = cap * ∑ t ∈ Icc lo H, (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
          pre τ s = S ∧ pre τ t ∈ C)) : ℝ) /
          #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ s = S)) := by rw [mul_sum]
    _ ≤ cap * (1 / (1 - r)) :=
        mul_le_mul_of_nonneg_left (mean_visits_from C hS hslo hH hr hret) hcap0
    _ = cap / (1 - r) := by ring

/-- **The edge charge with dyadic weights.** For a bad edge `u ⊂ q` with label `x`, put
`S = q ∪ {x}` (`|S| = a + 2`). With weights `m / z(t)²` where `t - a ≤ 2 z(t)` (`z(t)` the dyadic scale of
height `t`; in the pool `t - a` is at most the height of `t` above the bottom), the total charge over all
heights is at most `4m / ((m-a)(m-a-1)(1-r)) = O(1/m)`. -/
theorem edge_charge_dyadic (C : Finset (Finset α)) {a lo H : ℕ} {u S : Finset α} (huS : u ⊆ S)
    (hu : #u = a) (hS : #S = a + 2) (hslo : a + 2 ≤ lo) (hH : H ≤ Fintype.card α)
    (z : ℕ → ℕ) (hz : ∀ t ∈ Icc lo H, 0 < z t ∧ t - a ≤ 2 * z t) {r : ℝ} (hr : r < 1)
    (hret : ∀ q ∈ C, lo ≤ #q → #q ≤ H →
      (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
          pre τ #q = q ∧ ∃ i ∈ Ioc #q H, pre τ i ∈ C)) : ℝ) ≤
        r * #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ #q = q))) :
    ∑ t ∈ Icc lo H, (Fintype.card α : ℝ) / (z t : ℝ) ^ 2 *
        ((#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
          pre τ a = u ∧ S ⊆ pre τ t ∧ pre τ t ∈ C)) : ℝ) /
        #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a = u))) ≤
      4 * (Fintype.card α : ℝ) / (((Fintype.card α - a).descFactorial 2 : ℕ) : ℝ) / (1 - r) := by
  have hm2 : a + 2 ≤ Fintype.card α := hS ▸ card_le_univ S
  have hDm : (0:ℝ) < (((Fintype.card α - a).descFactorial 2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (by omega)
  have hcap : ∀ t ∈ Icc lo H, (Fintype.card α : ℝ) / (z t : ℝ) ^ 2 *
      (((t - a).descFactorial (a + 2 - a) : ℕ) : ℝ) /
      (((Fintype.card α - a).descFactorial (a + 2 - a) : ℕ) : ℝ) ≤
      4 * (Fintype.card α : ℝ) / (((Fintype.card α - a).descFactorial 2 : ℕ) : ℝ) := by
    intro t ht
    obtain ⟨hz0, hzt⟩ := hz t ht
    rw [Nat.add_sub_cancel_left]
    have hDt : (((t - a).descFactorial 2 : ℕ) : ℝ) ≤ 4 * (z t : ℝ) ^ 2 := by
      have h1 : (t - a).descFactorial 2 ≤ (t - a) ^ 2 := Nat.descFactorial_le_pow _ _
      have h2 : (t - a) ^ 2 ≤ (2 * z t) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h3 : (t - a).descFactorial 2 ≤ 4 * (z t) ^ 2 := by nlinarith
      exact_mod_cast h3
    have hzr : (0:ℝ) < (z t : ℝ) := by exact_mod_cast hz0
    have hzpos : (0:ℝ) < (z t : ℝ) ^ 2 := by positivity
    rw [div_le_div_iff_of_pos_right hDm, div_mul_eq_mul_div, div_le_iff₀ hzpos]
    have hm0 : (0:ℝ) ≤ (Fintype.card α : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hDt hm0]
  exact edge_charge C huS hu hS hslo hH (fun t => (Fintype.card α : ℝ) / (z t : ℝ) ^ 2)
    (fun t _ => by positivity) (by positivity) hr hcap hret

/-! ## The bridge enlargement (C4) -/

/-- Sets of size `b` between `A ⊆ B` number `C(|B| - |A|, b - |A|)`. -/
lemma interval_count {A B : Finset α} {b : ℕ} (hAB : A ⊆ B) (hAb : #A ≤ b) :
    #((powersetCard b (univ : Finset α)).filter (fun y => A ⊆ y ∧ y ⊆ B)) =
      (#B - #A).choose (b - #A) := by
  have hbij : #((powersetCard b (univ : Finset α)).filter (fun y => A ⊆ y ∧ y ⊆ B)) =
      #(powersetCard (b - #A) (B \ A)) := by
    apply card_nbij' (fun y => y \ A) (fun C => A ∪ C)
    · intro y hy
      simp only [coe_filter, mem_powersetCard, subset_univ, true_and, Set.mem_setOf_eq] at hy
      simp only [mem_coe, mem_powersetCard]
      refine ⟨sdiff_subset_sdiff hy.2.2 (Subset.refl A), ?_⟩
      have := card_sdiff_add_card_eq_card hy.2.1; omega
    · intro C hC
      simp only [mem_coe, mem_powersetCard] at hC
      simp only [coe_filter, mem_powersetCard, subset_univ, true_and, Set.mem_setOf_eq]
      have hdisj : Disjoint A C := by
        rw [disjoint_left]; intro x hxA hxC; exact (mem_sdiff.mp (hC.1 hxC)).2 hxA
      refine ⟨by rw [card_union_of_disjoint hdisj, hC.2]; omega, subset_union_left, ?_⟩
      exact union_subset hAB (fun x hx => (mem_sdiff.mp (hC.1 hx)).1)
    · intro y hy
      simp only [coe_filter, mem_powersetCard, subset_univ, true_and, Set.mem_setOf_eq] at hy
      simp only [union_sdiff_of_subset hy.2.1]
    · intro C hC
      simp only [mem_coe, mem_powersetCard] at hC
      ext x; simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨h | h, hx⟩
        · exact absurd h hx
        · exact h
      · intro hx; exact ⟨Or.inr hx, (mem_sdiff.mp (hC.1 hx)).2⟩
  rw [hbij, card_powersetCard, card_sdiff_of_subset hAB]

/-- Given `X_a = u` and `X_t = w`, the orderings whose site of size `b` lies in a family `G` number
`#{y ∈ G : u ⊆ y ⊆ w, |y| = b} · a! (b-a)! (t-b)! (m-t)!`. -/
theorem bridge_family {a b t : ℕ} {u w : Finset α} (G : Finset (Finset α)) (huw : u ⊆ w)
    (hu : #u = a) (hw : #w = t) (hab : a ≤ b) (hbt : b ≤ t) :
    #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
      pre τ a = u ∧ pre τ t = w ∧ pre τ b ∈ G)) =
      #((powersetCard b (univ : Finset α)).filter (fun y => u ⊆ y ∧ y ⊆ w ∧ y ∈ G)) *
        (a ! * (b - a)! * (t - b)! * (Fintype.card α - t)!) := by
  have htm : t ≤ Fintype.card α := hw ▸ card_le_univ w
  rw [card_eq_sum_card_fiberwise (f := fun τ => pre τ b)
    (t := (powersetCard b (univ : Finset α)).filter (fun y => u ⊆ y ∧ y ⊆ w ∧ y ∈ G))]
  · have hterm : ∀ y ∈ (powersetCard b (univ : Finset α)).filter (fun y => u ⊆ y ∧ y ⊆ w ∧ y ∈ G),
        #((univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
          pre τ a = u ∧ pre τ t = w ∧ pre τ b ∈ G)).filter (fun τ => pre τ b = y)) =
          a ! * (b - a)! * (t - b)! * (Fintype.card α - t)! := by
      intro y hy
      simp only [mem_filter, mem_powersetCard, subset_univ, true_and] at hy
      rw [filter_filter, ← flag3 hy.2.1 hy.2.2.1 hu hy.1 hw]
      congr 1
      apply filter_congr; intro τ _
      constructor
      · rintro ⟨⟨h1, h2, _⟩, h3⟩; exact ⟨h1, h3, h2⟩
      · rintro ⟨h1, h3, h2⟩; exact ⟨⟨h1, h2, h3 ▸ hy.2.2.2⟩, h3⟩
    rw [sum_congr rfl hterm, sum_const, smul_eq_mul]
  · intro τ hτ
    try simp only [mem_coe] at hτ ⊢
    simp only [mem_filter, mem_univ, true_and] at hτ
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
    obtain ⟨h1, h2, h3⟩ := hτ
    exact ⟨card_pre τ (le_trans hbt htm), h1 ▸ pre_mono τ hab, h2 ▸ pre_mono τ hbt, h3⟩

/-- Given `X_a = u` and `X_t = w ∋ x` (`x ∉ u`), `P(x ∉ X_b) = (t-b)/(t-a)`. -/
theorem bridge_avoid {a b t : ℕ} {u w : Finset α} {x : α} (huw : u ⊆ w) (hu : #u = a)
    (hw : #w = t) (hab : a ≤ b) (hbt : b ≤ t) (hxw : x ∈ w) (hxu : x ∉ u) :
    #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
      pre τ a = u ∧ pre τ t = w ∧ pre τ b ∈ (univ : Finset (Finset α)).filter (fun y => x ∉ y))) *
        (t - a) =
      #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a = u ∧ pre τ t = w)) * (t - b) := by
  rw [bridge_family _ huw hu hw hab hbt, pair_count huw hu hw]
  have hcount : (powersetCard b (univ : Finset α)).filter
      (fun y => u ⊆ y ∧ y ⊆ w ∧ y ∈ (univ : Finset (Finset α)).filter (fun y => x ∉ y)) =
      (powersetCard b (univ : Finset α)).filter (fun y => u ⊆ y ∧ y ⊆ w.erase x) := by
    apply filter_congr; intro y _
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, fun z hz => mem_erase.mpr ⟨fun hzx => h3 (hzx ▸ hz), h2 hz⟩⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun z hz => (mem_erase.mp (h2 hz)).2, fun hx => (mem_erase.mp (h2 hx)).1 rfl⟩
  have huw' : u ⊆ w.erase x := fun z hz => mem_erase.mpr ⟨fun h => hxu (h ▸ hz), huw hz⟩
  rw [hcount, interval_count huw' (by omega), card_erase_of_mem hxw, hu, hw]
  have hta : a < t := by
    have := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨huw, fun h => hxu (h ▸ hxw)⟩); omega
  -- C(t-a-1, b-a) (b-a)! (t-b)! (t-a) = (t-a)! (t-b)
  rcases Nat.eq_or_lt_of_le hbt with hbt' | hbt'
  · -- b = t: no y avoids x, both sides vanish
    subst hbt'
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.sub_self]; ring
  · have h1 := Nat.choose_mul_factorial_mul_factorial (n := t - 1 - a) (k := b - a) (by omega)
    rw [show t - 1 - a - (b - a) = t - b - 1 by omega] at h1
    have h2 : (t - b - 1)! * (t - b) = (t - b)! := by
      rw [show t - b = (t - b - 1) + 1 by omega, Nat.factorial_succ]; simp [mul_comm]
    have h3 : (t - 1 - a)! * (t - a) = (t - a)! := by
      rw [show t - a = (t - 1 - a) + 1 by omega, Nat.factorial_succ]; simp [mul_comm]
    calc (t - 1 - a).choose (b - a) * (a ! * (b - a)! * (t - b)! * (Fintype.card α - t)!) *
          (t - a)
        = ((t - 1 - a).choose (b - a) * (b - a)! * (t - b - 1)!) * (t - b) *
            (a ! * (Fintype.card α - t)! * (t - a)) := by rw [← h2]; ring
      _ = (t - 1 - a)! * (t - a) * (a ! * (Fintype.card α - t)! * (t - b)) := by rw [h1]; ring
      _ = a ! * (t - a)! * (Fintype.card α - t)! * (t - b) := by rw [h3]; ring

/-- **The bridge enlargement (C4).** Conditional also on any event `P` of the past at level `a`,
`P(x ∉ X_b | X_a = u, P, X_t = w) = (t-b)/(t-a)`. In particular, when `2(t-b) ≥ t-a`, the chance of
`x ∉ X_b` is at least `1/2`. -/
theorem bridge_avoid_past {a b t : ℕ} {u w : Finset α} {x : α} (P : (ℕ → Finset α) → Prop)
    [DecidablePred P] (hP : ∀ f g : ℕ → Finset α, (∀ i, i ≤ a → f i = g i) → (P f ↔ P g))
    (huw : u ⊆ w) (hu : #u = a) (hw : #w = t) (hab : a ≤ b) (hbt : b ≤ t) (hxw : x ∈ w)
    (hxu : x ∉ u) :
    #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
      pre τ a = u ∧ P (pre τ) ∧ (pre τ t = w ∧ x ∉ pre τ b))) * (t - a) =
      #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
        pre τ a = u ∧ P (pre τ) ∧ pre τ t = w)) * (t - b) := by
  have hQ1 := markov (a := a) (v := u) P (fun f => f t = w ∧ x ∉ f b) hP
    (fun f g hfg => by rw [hfg t (by omega), hfg b hab])
  have hQ2 := markov (a := a) (v := u) P (fun f => f t = w) hP
    (fun f g hfg => by rw [hfg t (by omega)])
  have hU : 0 < #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a = u)) := by
    rw [level_count hu]; exact Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have hB := bridge_avoid huw hu hw hab hbt hxw hxu
  have hB' : #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
      pre τ a = u ∧ (pre τ t = w ∧ x ∉ pre τ b))) * (t - a) =
      #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a = u ∧ pre τ t = w)) * (t - b) := by
    rw [← hB]; congr 2; apply filter_congr; intro τ _; simp
  -- combine: both sides times #{X_a = u} agree
  apply Nat.eq_of_mul_eq_mul_right hU
  generalize #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
    pre τ a = u ∧ P (pre τ) ∧ (pre τ t = w ∧ x ∉ pre τ b))) = X at hQ1 ⊢
  generalize #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a = u)) = U at hQ1 hQ2 ⊢
  generalize #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
    pre τ a = u ∧ P (pre τ))) = Pc at hQ1 hQ2
  generalize #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
    pre τ a = u ∧ (pre τ t = w ∧ x ∉ pre τ b))) = Y at hQ1 hB'
  generalize #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
    pre τ a = u ∧ pre τ t = w)) = Z at hB' hQ2
  generalize #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
    pre τ a = u ∧ P (pre τ) ∧ pre τ t = w)) = W at hQ2 ⊢
  calc X * (t - a) * U = (X * U) * (t - a) := by ring
    _ = (Pc * Y) * (t - a) := by rw [hQ1]
    _ = Pc * (Y * (t - a)) := by ring
    _ = Pc * (Z * (t - b)) := by rw [hB']
    _ = (Pc * Z) * (t - b) := by ring
    _ = (W * U) * (t - b) := by rw [hQ2]
    _ = W * (t - b) * U := by ring

/-! ## The weighted Markov property and averaging over the past (C7) -/

/-- **Weighted Markov property.** Given `X_a = v`, a function `F` of the past and a function `G` of the
future satisfy `E[F G | X_a = v] = E[F | X_a = v] E[G | X_a = v]`, in counting form. -/
theorem markov_sum {a : ℕ} {v : Finset α} (F G : (ℕ → Finset α) → ℝ)
    (hF : ∀ f g : ℕ → Finset α, (∀ i, i ≤ a → f i = g i) → F f = F g)
    (hG : ∀ f g : ℕ → Finset α, (∀ i, a ≤ i → f i = g i) → G f = G g) :
    (∑ τ ∈ univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a = v),
        F (pre τ) * G (pre τ)) *
        (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a = v)) : ℝ) =
      (∑ τ ∈ univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a = v), F (pre τ)) *
        (∑ τ ∈ univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a = v), G (pre τ)) := by
  obtain ⟨S, hS⟩ : ∃ S : Finset (α ≃ Fin (Fintype.card α)),
      S = univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a = v) := ⟨_, rfl⟩
  rw [← hS]
  have hmem : ∀ τ ∈ S, pre τ a = v := by
    intro τ hτ; rw [hS] at hτ; exact (mem_filter.mp hτ).2
  have hL : (∑ τ ∈ S, F (pre τ) * G (pre τ)) * (#S : ℝ) =
      ∑ p ∈ S ×ˢ S, F (pre p.1) * G (pre p.1) := by
    rw [sum_product]
    simp only [sum_const, nsmul_eq_mul]
    rw [sum_mul]; apply sum_congr rfl; intro τ _; ring
  have hR : (∑ τ ∈ S, F (pre τ)) * (∑ τ ∈ S, G (pre τ)) =
      ∑ p ∈ S ×ˢ S, F (pre p.1) * G (pre p.2) := by
    rw [sum_mul_sum, sum_product]
  rw [hL, hR]
  apply sum_nbij' (fun p => (splice v p.1 p.2, splice v p.2 p.1))
    (fun p => (splice v p.1 p.2, splice v p.2 p.1))
  · rintro ⟨σ₁, σ₂⟩ hp
    try simp only [mem_coe] at hp ⊢
    rw [mem_product] at hp ⊢
    have h1 := hmem σ₁ hp.1
    have h2 := hmem σ₂ hp.2
    rw [hS]
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨by rw [pre_splice_low h1 h2 le_rfl, h1], by rw [pre_splice_low h2 h1 le_rfl, h2]⟩
  · rintro ⟨σ₁, σ₂⟩ hp
    try simp only [mem_coe] at hp ⊢
    rw [mem_product] at hp ⊢
    have h1 := hmem σ₁ hp.1
    have h2 := hmem σ₂ hp.2
    rw [hS]
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨by rw [pre_splice_low h1 h2 le_rfl, h1], by rw [pre_splice_low h2 h1 le_rfl, h2]⟩
  · rintro ⟨σ₁, σ₂⟩ hp
    try simp only [mem_coe] at hp
    rw [mem_product] at hp
    have h1 := hmem σ₁ hp.1
    have h2 := hmem σ₂ hp.2
    simp only [Prod.mk.injEq]
    exact ⟨splice_splice h1 h2, splice_splice h2 h1⟩
  · rintro ⟨σ₁, σ₂⟩ hp
    try simp only [mem_coe] at hp
    rw [mem_product] at hp
    have h1 := hmem σ₁ hp.1
    have h2 := hmem σ₂ hp.2
    simp only [Prod.mk.injEq]
    exact ⟨splice_splice h1 h2, splice_splice h2 h1⟩
  · rintro ⟨σ₁, σ₂⟩ hp
    rw [mem_product] at hp
    have h1 := hmem σ₁ hp.1
    have h2 := hmem σ₂ hp.2
    simp only
    rw [hF (pre (splice v σ₁ σ₂)) (pre σ₁) (fun i hi => pre_splice_low h1 h2 hi),
      hG (pre (splice v σ₂ σ₁)) (pre σ₁) (fun i hi => pre_splice_high h2 h1 hi)]

/-- **Averaging over the past site (C7).** Let `Ψ` depend only on the sites of size `≤ c`, and let
`v ⊆ w` have sizes `b ≥ c` and `t`. Then `E[Ψ | X_b = v, X_t = w]` is the average, over the `c`-subsets
`y` of `v`, of `E[Ψ | X_c = y]`:
`(Σ_{X_b = v, X_t = w} Ψ) C(b, c) = #{X_b = v, X_t = w} · Σ_y (Σ_{X_c = y} Ψ) / #{X_c = y}`.
In C7, `Ψ = Y_x`, `c = b - s`, and `w ∖ y = D ∪ S` is the enlarged missing set, so
`f_x(D) = avgUp h` with `h(D⁺) = E[Y_x | X_{b-s} = w ∖ D⁺]`. -/
theorem avg_past {c b t : ℕ} {v w : Finset α} (hvw : v ⊆ w) (hv : #v = b) (hw : #w = t)
    (hcb : c ≤ b) (Ψ : (ℕ → Finset α) → ℝ)
    (hΨ : ∀ f g : ℕ → Finset α, (∀ i, i ≤ c → f i = g i) → Ψ f = Ψ g) :
    (∑ τ ∈ univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v ∧ pre τ t = w),
        Ψ (pre τ)) * (b.choose c : ℝ) =
      (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v ∧ pre τ t = w)) : ℝ) *
        ∑ y ∈ powersetCard c v,
          (∑ τ ∈ univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ c = y), Ψ (pre τ)) /
            (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ c = y)) : ℝ) := by
  have hbt : b ≤ t := hv ▸ hw ▸ card_le_card hvw
  have htm : t ≤ Fintype.card α := hw ▸ card_le_univ w
  -- split the sum by the value of the site of size c
  have hmaps : ∀ τ ∈ univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v ∧ pre τ t = w),
      pre τ c ∈ powersetCard c v := by
    intro τ hτ
    simp only [mem_filter, mem_univ, true_and] at hτ
    rw [mem_powersetCard]
    exact ⟨hτ.1 ▸ pre_mono τ hcb, card_pre τ (le_trans hcb (le_trans hbt htm))⟩
  have hsplit : ∑ τ ∈ univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v ∧ pre τ t = w),
      Ψ (pre τ) = ∑ y ∈ powersetCard c v,
        ∑ τ ∈ univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
          pre τ c = y ∧ pre τ b = v ∧ pre τ t = w), Ψ (pre τ) := by
    rw [← sum_fiberwise_of_maps_to (g := fun τ => pre τ c) (t := powersetCard c v)
      (fun τ hτ => hmaps τ hτ)]
    apply sum_congr rfl; intro y _
    rw [filter_filter]
    apply sum_congr _ (fun _ _ => rfl)
    apply filter_congr; intro τ _
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h3, h1, h2⟩
    · rintro ⟨h3, h1, h2⟩; exact ⟨⟨h1, h2⟩, h3⟩
  -- each piece by the weighted Markov property at level c
  have hpiece : ∀ y ∈ powersetCard c v,
      ∑ τ ∈ univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
          pre τ c = y ∧ pre τ b = v ∧ pre τ t = w), Ψ (pre τ) =
        ((c ! * (b - c)! * (t - b)! * (Fintype.card α - t)! : ℕ) : ℝ) *
          ((∑ τ ∈ univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ c = y), Ψ (pre τ)) /
            (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ c = y)) : ℝ)) := by
    intro y hy
    rw [mem_powersetCard] at hy
    have hU : (0:ℝ) < #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ c = y)) := by
      rw [level_count hy.2]
      exact_mod_cast Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    have hmk := markov_sum (a := c) (v := y) Ψ
      (fun f => if f b = v ∧ f t = w then (1:ℝ) else 0) hΨ
      (fun f g hfg => by rw [hfg b hcb, hfg t (le_trans hcb hbt)])
    have hlhs : ∑ τ ∈ univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ c = y),
        Ψ (pre τ) * (if pre τ b = v ∧ pre τ t = w then (1:ℝ) else 0) =
        ∑ τ ∈ univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
          pre τ c = y ∧ pre τ b = v ∧ pre τ t = w), Ψ (pre τ) := by
      simp only [mul_ite, mul_one, mul_zero]
      rw [← sum_filter, filter_filter]
    have hG : ∑ τ ∈ univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ c = y),
        (if pre τ b = v ∧ pre τ t = w then (1:ℝ) else 0) =
        ((c ! * (b - c)! * (t - b)! * (Fintype.card α - t)! : ℕ) : ℝ) := by
      rw [← sum_filter, filter_filter, sum_const, nsmul_eq_mul, mul_one,
        flag3 hy.1 hvw hy.2 hv hw]
    rw [hlhs, hG] at hmk
    rw [mul_div_assoc', eq_div_iff hU.ne', hmk]; ring
  rw [hsplit, sum_congr rfl hpiece, ← mul_sum, pair_count hvw hv hw]
  have hK : ((c ! * (b - c)! * (t - b)! * (Fintype.card α - t)! : ℕ) : ℝ) * (b.choose c : ℝ) =
      ((b ! * (t - b)! * (Fintype.card α - t)! : ℕ) : ℝ) := by
    have := Nat.choose_mul_factorial_mul_factorial hcb
    rw [← this]; push_cast; ring
  rw [← hK]; ring

/-! ## Pivot bookkeeping (C9) -/

/-- The return inequality conditioned on a fixed earlier site, in counting form: from every live site
at height `t`, given also `X_s = S`, a later live site comes with chance at most `r`. -/
theorem return_from (C : Finset (Finset α)) {s lo H : ℕ} {S : Finset α}
    (hslo : s ≤ lo) (hH : H ≤ Fintype.card α) {r : ℝ}
    (hret : ∀ u ∈ C, lo ≤ #u → #u ≤ H →
      (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
          pre τ #u = u ∧ ∃ i ∈ Ioc #u H, pre τ i ∈ C)) : ℝ) ≤
        r * #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ #u = u)))
    {t : ℕ} (ht : t ∈ Icc lo H) :
    (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
        pre τ s = S ∧ pre τ t ∈ C ∧ ∃ j ∈ Ioc t H, pre τ j ∈ C)) : ℝ) ≤
      r * #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ s = S ∧ pre τ t ∈ C)) := by
  have htH : t ≤ H := (mem_Icc.mp ht).2
  have hlot : lo ≤ t := (mem_Icc.mp ht).1
  have hmA : ∀ τ ∈ univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
      pre τ s = S ∧ pre τ t ∈ C ∧ ∃ j ∈ Ioc t H, pre τ j ∈ C),
      pre τ t ∈ C.filter (fun u => #u = t) := by
    intro τ hτ
    rw [mem_filter] at hτ
    simp only [mem_filter]
    exact ⟨hτ.2.2.1, card_pre τ (le_trans htH hH)⟩
  have hmB : ∀ τ ∈ univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ s = S ∧ pre τ t ∈ C),
      pre τ t ∈ C.filter (fun u => #u = t) := by
    intro τ hτ
    rw [mem_filter] at hτ
    simp only [mem_filter]
    exact ⟨hτ.2.2, card_pre τ (le_trans htH hH)⟩
  rw [card_eq_sum_card_fiberwise hmA, card_eq_sum_card_fiberwise hmB]
  push_cast
  rw [mul_sum]
  apply sum_le_sum
  intro u hu
  simp only [mem_filter] at hu
  have hut : #u = t := hu.2
  have h := hret u hu.1 (by omega) (by omega)
  rw [hut] at h
  have hmk := markov (a := t) (v := u) (fun f => f s = S) (fun f => ∃ i ∈ Ioc t H, f i ∈ C)
    (fun f g hfg => by rw [hfg s (by omega)])
    (fun f g hfg => by
      constructor
      · rintro ⟨i, hi, hiC⟩; exact ⟨i, hi, by rw [← hfg i (mem_Ioc.mp hi).1.le]; exact hiC⟩
      · rintro ⟨i, hi, hiC⟩; exact ⟨i, hi, by rw [hfg i (mem_Ioc.mp hi).1.le]; exact hiC⟩)
  have fA : (univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
      pre τ s = S ∧ pre τ t ∈ C ∧ ∃ j ∈ Ioc t H, pre τ j ∈ C)).filter (fun τ => pre τ t = u) =
      univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
        pre τ t = u ∧ pre τ s = S ∧ ∃ i ∈ Ioc t H, pre τ i ∈ C) := by
    rw [filter_filter]; apply filter_congr; intro τ _
    constructor
    · rintro ⟨⟨h0, _, h2⟩, h3⟩; exact ⟨h3, h0, h2⟩
    · rintro ⟨h3, h0, h2⟩; exact ⟨⟨h0, h3 ▸ hu.1, h2⟩, h3⟩
  have fB : (univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ s = S ∧ pre τ t ∈ C)).filter
      (fun τ => pre τ t = u) =
      univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t = u ∧ pre τ s = S) := by
    rw [filter_filter]; apply filter_congr; intro τ _
    constructor
    · rintro ⟨⟨h0, _⟩, h3⟩; exact ⟨h3, h0⟩
    · rintro ⟨h3, h0⟩; exact ⟨⟨h0, h3 ▸ hu.1⟩, h3⟩
  rw [fA, fB]
  have hlevel : (0:ℝ) < #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t = u)) := by
    rw [level_count hut]
    exact_mod_cast Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have hmk' : (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
      pre τ t = u ∧ pre τ s = S ∧ ∃ i ∈ Ioc t H, pre τ i ∈ C)) : ℝ) *
      #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t = u)) =
      #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t = u ∧ pre τ s = S)) *
      #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
        pre τ t = u ∧ ∃ i ∈ Ioc t H, pre τ i ∈ C)) := by exact_mod_cast hmk
  have hnn : (0:ℝ) ≤ #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
      pre τ t = u ∧ pre τ s = S)) := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left h hnn
  rw [← hmk'] at this
  nlinarith

/-- **Visits that require a set of points (C9.1, C9.4).** Let `v` have size `b ≤ lo`, and suppose every
live site of height in `lo..H` that contains `v` also contains a set `R`. With return chance at most
`r < 1` at the live sites, `Σ_{t=lo}^{H} P(X_t ∈ C | X_b = v) ≤ P(R ⊆ X_H | X_b = v) / (1 - r)`. -/
theorem visits_given_required (C : Finset (Finset α)) {b lo H : ℕ} {v R : Finset α}
    (hblo : b ≤ lo) (hH : H ≤ Fintype.card α) {r : ℝ} (hr : r < 1)
    (hreq : ∀ q ∈ C, v ⊆ q → lo ≤ #q → #q ≤ H → R ⊆ q)
    (hret : ∀ u ∈ C, lo ≤ #u → #u ≤ H →
      (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
          pre τ #u = u ∧ ∃ i ∈ Ioc #u H, pre τ i ∈ C)) : ℝ) ≤
        r * #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ #u = u))) :
    ∑ t ∈ Icc lo H, (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
        pre τ b = v ∧ pre τ t ∈ C)) : ℝ) ≤
      (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v ∧ R ⊆ pre τ H)) : ℝ) /
        (1 - r) := by
  obtain ⟨P, hP⟩ : ∃ P : Finset (α ≃ Fin (Fintype.card α)),
      P = univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v ∧ R ⊆ pre τ H) := ⟨_, rfl⟩
  rw [← hP]
  -- a live visit forces the required set by height H
  have hforce : ∀ t ∈ Icc lo H,
      univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v ∧ pre τ t ∈ C) =
        P.filter (fun τ => pre τ t ∈ C) := by
    intro t ht
    rw [hP, filter_filter]; apply filter_congr; intro τ _
    have htH : t ≤ H := (mem_Icc.mp ht).2
    have hlot : lo ≤ t := (mem_Icc.mp ht).1
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨h1, ?_⟩, h2⟩
      have hvq : v ⊆ pre τ t := h1 ▸ pre_mono τ (le_trans hblo hlot)
      have hc := card_pre τ (le_trans htH hH)
      exact (hreq _ h2 hvq (by omega) (by omega)).trans (pre_mono τ htH)
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
  rw [sum_congr rfl (fun t ht => by rw [hforce t ht])]
  rcases Nat.eq_zero_or_pos #P with h0 | hpos
  · rw [card_eq_zero.mp h0]; simp
  have hPpos : (0:ℝ) < #P := by exact_mod_cast hpos
  have hvm : ∀ (V : (α ≃ Fin (Fintype.card α)) → Finset ℕ) (t : ℕ),
      ChainEdgeTransfer.visitMass P (fun _ => 1 / (#P : ℝ)) V t =
        (#(P.filter (fun τ => t ∈ V τ)) : ℝ) / #P := by
    intro V t
    unfold ChainEdgeTransfer.visitMass
    rw [← sum_filter, sum_const, nsmul_eq_mul]; ring
  have hone : ∑ p ∈ P, (fun _ => 1 / (#P : ℝ)) p ≤ 1 := by
    rw [sum_const, nsmul_eq_mul, mul_one_div, div_self hPpos.ne']
  have hreturn : ∀ t ∈ Icc lo H,
      ChainEdgeTransfer.visitMass P (fun _ => 1 / (#P : ℝ))
        (fun τ => ChainEdgeTransfer.followed ((Icc lo H).filter (fun i => pre τ i ∈ C))) t ≤
      r * ChainEdgeTransfer.visitMass P (fun _ => 1 / (#P : ℝ))
        (fun τ => (Icc lo H).filter (fun i => pre τ i ∈ C)) t := by
    intro t ht
    rw [hvm, hvm, mul_div_assoc']
    apply div_le_div_of_nonneg_right _ hPpos.le
    have htH : t ≤ H := (mem_Icc.mp ht).2
    have hlot : lo ≤ t := (mem_Icc.mp ht).1
    have eA : P.filter (fun τ => t ∈ ChainEdgeTransfer.followed
        ((Icc lo H).filter (fun i => pre τ i ∈ C))) =
        univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
          pre τ b = v ∧ pre τ t ∈ C ∧ ∃ j ∈ Ioc t H, pre τ j ∈ C) := by
      have := hforce t ht
      ext τ
      rw [mem_filter, mem_filter]
      simp only [mem_univ, true_and]
      unfold ChainEdgeTransfer.followed
      simp only [mem_filter, mem_Icc, mem_Ioc]
      constructor
      · rintro ⟨hτP, ⟨_, h1⟩, j, ⟨⟨_, hj⟩, hjC⟩, htj⟩
        rw [hP, mem_filter] at hτP
        exact ⟨hτP.2.1, h1, j, ⟨htj, hj⟩, hjC⟩
      · rintro ⟨h0, h1, j, ⟨htj, hj⟩, hjC⟩
        have hin : τ ∈ univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
            pre τ b = v ∧ pre τ t ∈ C) := by simp [h0, h1]
        rw [this, mem_filter] at hin
        exact ⟨hin.1, ⟨⟨hlot, htH⟩, h1⟩, j, ⟨⟨by omega, hj⟩, hjC⟩, htj⟩
    have eB : P.filter (fun τ => t ∈ (Icc lo H).filter (fun i => pre τ i ∈ C)) =
        univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v ∧ pre τ t ∈ C) := by
      rw [hforce t ht]; apply filter_congr; intro τ _
      simp only [mem_filter, mem_Icc]
      constructor
      · rintro ⟨_, h⟩; exact h
      · intro h; exact ⟨⟨hlot, htH⟩, h⟩
    rw [eA, eB]
    exact return_from C hblo hH hret ht
  have key := ChainEdgeTransfer.restart_bound P (fun _ => 1 / (#P : ℝ))
    (fun τ => (Icc lo H).filter (fun i => pre τ i ∈ C))
    (Icc lo H) r hr (fun _ _ => by positivity) hone (fun τ _ => filter_subset _ _) hreturn
  have hsum : ∑ t ∈ Icc lo H, (#(P.filter (fun τ => pre τ t ∈ C)) : ℝ) =
      (#P : ℝ) * ∑ t ∈ Icc lo H, ChainEdgeTransfer.visitMass P (fun _ => 1 / (#P : ℝ))
        (fun τ => (Icc lo H).filter (fun i => pre τ i ∈ C)) t := by
    rw [mul_sum]; apply sum_congr rfl; intro t ht
    rw [hvm]
    have : P.filter (fun τ => t ∈ (Icc lo H).filter (fun i => pre τ i ∈ C)) =
        P.filter (fun τ => pre τ t ∈ C) := by
      apply filter_congr; intro τ _; simp only [mem_filter]
      constructor
      · rintro ⟨_, h⟩; exact h
      · intro h; exact ⟨ht, h⟩
    rw [this]; field_simp
  rw [hsum]
  calc (#P : ℝ) * ∑ t ∈ Icc lo H, ChainEdgeTransfer.visitMass P (fun _ => 1 / (#P : ℝ))
        (fun τ => (Icc lo H).filter (fun i => pre τ i ∈ C)) t
      ≤ (#P : ℝ) * (1 / (1 - r)) := mul_le_mul_of_nonneg_left key (Nat.cast_nonneg _)
    _ = (#P : ℝ) / (1 - r) := by ring

/-- **No hit through a pivot (C9.2).** Let `Piv` be sites of size `b`, and suppose that from each of
them the chance of no live site in `(b, H]` is at least `1/2`. Then
`Σ_{v ∈ Piv} P(X_b = v, no live site in [lo, b]) ≤ 2 P(no live site in [lo, H])`, i.e.
`E[1_{pivot} h(X_b)] ≤ 2 p₀`. -/
theorem no_hit_pivot (C : Finset (Finset α)) {lo b H : ℕ} (Piv : Finset (Finset α))
    (hlob : lo ≤ b) (hbH : b ≤ H) (hPiv : ∀ v ∈ Piv, #v = b)
    (hg : ∀ v ∈ Piv, #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v)) ≤
      2 * #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
        pre τ b = v ∧ ∀ i ∈ Ioc b H, pre τ i ∉ C))) :
    ∑ v ∈ Piv, #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
        pre τ b = v ∧ ∀ i ∈ Icc lo b, pre τ i ∉ C)) ≤
      2 * #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => ∀ i ∈ Icc lo H, pre τ i ∉ C)) := by
  have hpiece : ∀ v ∈ Piv, #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
      pre τ b = v ∧ ∀ i ∈ Icc lo b, pre τ i ∉ C)) ≤
      2 * #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
        pre τ b = v ∧ (∀ i ∈ Icc lo b, pre τ i ∉ C) ∧ ∀ i ∈ Ioc b H, pre τ i ∉ C)) := by
    intro v hv
    have hU : 0 < #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v)) := by
      rw [level_count (hPiv v hv)]; exact Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    have hmk := markov (a := b) (v := v) (fun f => ∀ i ∈ Icc lo b, f i ∉ C)
      (fun f => ∀ i ∈ Ioc b H, f i ∉ C)
      (fun f g hfg => by
        constructor
        · intro h i hi; rw [← hfg i (mem_Icc.mp hi).2]; exact h i hi
        · intro h i hi; rw [hfg i (mem_Icc.mp hi).2]; exact h i hi)
      (fun f g hfg => by
        constructor
        · intro h i hi; rw [← hfg i (mem_Ioc.mp hi).1.le]; exact h i hi
        · intro h i hi; rw [hfg i (mem_Ioc.mp hi).1.le]; exact h i hi)
    apply Nat.le_of_mul_le_mul_right _ hU
    calc #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
          pre τ b = v ∧ ∀ i ∈ Icc lo b, pre τ i ∉ C)) *
          #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v))
        ≤ #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
            pre τ b = v ∧ ∀ i ∈ Icc lo b, pre τ i ∉ C)) *
          (2 * #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
            pre τ b = v ∧ ∀ i ∈ Ioc b H, pre τ i ∉ C))) := Nat.mul_le_mul_left _ (hg v hv)
      _ = 2 * (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
            pre τ b = v ∧ ∀ i ∈ Icc lo b, pre τ i ∉ C)) *
          #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
            pre τ b = v ∧ ∀ i ∈ Ioc b H, pre τ i ∉ C))) := by ring
      _ = 2 * (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
            pre τ b = v ∧ (∀ i ∈ Icc lo b, pre τ i ∉ C) ∧ ∀ i ∈ Ioc b H, pre τ i ∉ C)) *
          #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b = v))) := by rw [hmk]
      _ = _ := by ring
  calc ∑ v ∈ Piv, #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
          pre τ b = v ∧ ∀ i ∈ Icc lo b, pre τ i ∉ C))
      ≤ ∑ v ∈ Piv, 2 * #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
          pre τ b = v ∧ (∀ i ∈ Icc lo b, pre τ i ∉ C) ∧ ∀ i ∈ Ioc b H, pre τ i ∉ C)) :=
        sum_le_sum hpiece
    _ = 2 * #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ b ∈ Piv ∧
          (∀ i ∈ Icc lo b, pre τ i ∉ C) ∧ ∀ i ∈ Ioc b H, pre τ i ∉ C)) := by
        rw [← mul_sum]
        congr 1
        rw [card_eq_sum_card_fiberwise (f := fun τ => pre τ b) (t := Piv)]
        · apply sum_congr rfl; intro v hv
          rw [filter_filter]; congr 1; apply filter_congr; intro τ _
          constructor
          · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1 ▸ hv, h2, h3⟩, h1⟩
          · rintro ⟨⟨_, h2, h3⟩, h1⟩; exact ⟨h1, h2, h3⟩
        · intro τ hτ
          try simp only [mem_coe] at hτ ⊢
          rw [mem_filter] at hτ; exact hτ.2.1
    _ ≤ 2 * #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => ∀ i ∈ Icc lo H, pre τ i ∉ C)) := by
        apply Nat.mul_le_mul_left
        apply card_le_card
        intro τ hτ
        simp only [mem_filter, mem_univ, true_and] at hτ ⊢
        intro i hi
        rcases Nat.lt_or_ge b i with h | h
        · exact hτ.2.2 i (mem_Ioc.mpr ⟨h, (mem_Icc.mp hi).2⟩)
        · exact hτ.2.1 i (mem_Icc.mpr ⟨(mem_Icc.mp hi).1, h⟩)

/-- **Labels acquired by the pivot (C9.3).** The chance that some live site at a height `a ∈ [lo, b]`
has its label inside `X_b` is at most `Σ_a Σ_{u ∈ C_a} P(X_a = u) (b - a)/(m - a)`; this bounds
`E[e(X_b)]`. -/
theorem label_in_pivot (C : Finset (Finset α)) (lab : Finset α → Option α) {lo b : ℕ}
    (hlab : ∀ u ∈ C, ∀ y, lab u = some y → y ∉ u) (hb : b + 1 ≤ Fintype.card α) :
    (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
        ∃ a ∈ Icc lo b, pre τ a ∈ C ∧ ∃ y, lab (pre τ a) = some y ∧ y ∈ pre τ b)) : ℝ) ≤
      ∑ a ∈ Icc lo b, ∑ u ∈ C.filter (fun u => #u = a),
        (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a = u)) : ℝ) *
          (((b - a : ℕ) : ℝ) / ((Fintype.card α - a : ℕ) : ℝ)) := by
  -- the event for one site
  obtain ⟨T, hTdef⟩ : ∃ T : Finset α → Finset (α ≃ Fin (Fintype.card α)),
      T = fun u => univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
        pre τ #u = u ∧ ∃ y, lab u = some y ∧ y ∈ pre τ b) := ⟨_, rfl⟩
  have hcover : univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
      ∃ a ∈ Icc lo b, pre τ a ∈ C ∧ ∃ y, lab (pre τ a) = some y ∧ y ∈ pre τ b) ⊆
      (Icc lo b).biUnion (fun a => (C.filter (fun u => #u = a)).biUnion T) := by
    intro τ hτ
    simp only [mem_filter, mem_univ, true_and] at hτ
    obtain ⟨a, ha, haC, y, hy, hyb⟩ := hτ
    rw [mem_biUnion]
    refine ⟨a, ha, ?_⟩
    rw [mem_biUnion]
    have hca : #(pre τ a) = a := card_pre τ (by have := (mem_Icc.mp ha).2; omega)
    refine ⟨pre τ a, by simp only [mem_filter]; exact ⟨haC, hca⟩, ?_⟩
    rw [hTdef]; simp only [mem_filter, mem_univ, true_and]
    exact ⟨by rw [hca], y, hy, hyb⟩
  have hsite : ∀ a ∈ Icc lo b, ∀ u ∈ C.filter (fun u => #u = a),
      (#(T u) : ℝ) ≤ (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a = u)) : ℝ) *
        (((b - a : ℕ) : ℝ) / ((Fintype.card α - a : ℕ) : ℝ)) := by
    intro a ha u hu
    simp only [mem_filter] at hu
    have hab : a ≤ b := (mem_Icc.mp ha).2
    have hma : (0:ℝ) < ((Fintype.card α - a : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < Fintype.card α - a by omega)
    rcases hl : lab u with _ | y
    · have : T u = ∅ := by
        rw [hTdef]; ext τ; simp [hl]
      rw [this, card_empty, Nat.cast_zero]; positivity
    · have hyu : y ∉ u := hlab u hu.1 y hl
      rcases Nat.eq_or_lt_of_le hab with heq | hlt
      · -- a = b: the label cannot lie in X_b = u
        have : T u = ∅ := by
          rw [hTdef]; ext τ
          simp only [mem_filter, mem_univ, true_and, hl, Option.some.injEq, exists_eq_left',
            notMem_empty, iff_false, not_and]
          intro h1 hyb
          rw [hu.2, heq] at h1
          rw [h1] at hyb; exact hyu hyb
        rw [this, card_empty, Nat.cast_zero]; positivity
      · have hsp := superset_prob (subset_insert y u) hu.2 (card_insert_of_notMem hyu)
          (by omega) (show b ≤ Fintype.card α by omega)
        rw [show #u + 1 - a = 1 by omega, Nat.descFactorial_one, Nat.descFactorial_one] at hsp
        have hTeq : T u = univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
            pre τ a = u ∧ insert y u ⊆ pre τ b) := by
          rw [hTdef]; apply filter_congr; intro τ _
          simp only [hl, Option.some.injEq, exists_eq_left', hu.2]
          constructor
          · rintro ⟨h1, h2⟩
            refine ⟨h1, insert_subset h2 ?_⟩
            rw [← h1]; exact pre_mono τ hab
          · rintro ⟨h1, h2⟩; exact ⟨h1, h2 (mem_insert_self y u)⟩
        rw [hTeq]
        have hsp' : (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
            pre τ a = u ∧ insert y u ⊆ pre τ b)) : ℝ) * ((Fintype.card α - a : ℕ) : ℝ) =
            (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a = u)) : ℝ) *
              ((b - a : ℕ) : ℝ) := by exact_mod_cast hsp
        rw [mul_div_assoc', le_div_iff₀ hma, hsp']
  calc (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
        ∃ a ∈ Icc lo b, pre τ a ∈ C ∧ ∃ y, lab (pre τ a) = some y ∧ y ∈ pre τ b)) : ℝ)
      ≤ (#((Icc lo b).biUnion (fun a => (C.filter (fun u => #u = a)).biUnion T)) : ℝ) := by
        exact_mod_cast card_le_card hcover
    _ ≤ ∑ a ∈ Icc lo b, ∑ u ∈ C.filter (fun u => #u = a), (#(T u) : ℝ) := by
        have h1 := card_biUnion_le (s := Icc lo b)
          (t := fun a => (C.filter (fun u => #u = a)).biUnion T)
        have h2 : ∀ a ∈ Icc lo b, #((C.filter (fun u => #u = a)).biUnion T) ≤
            ∑ u ∈ C.filter (fun u => #u = a), #(T u) := fun a _ => card_biUnion_le
        have h3 := le_trans h1 (sum_le_sum h2)
        exact_mod_cast h3
    _ ≤ _ := sum_le_sum (fun a ha => sum_le_sum (fun u hu => hsite a ha u hu))

/-! ## Short gaps (C3) -/

/-- **Short gaps (C3).** Each live height starts at most one gap; the expected number of live heights
`a ∈ [lo, H]` whose next live height comes within `ℓ(a)` steps is at most
`Σ_a Σ_{u ∈ C_a} P(X_a = u) [ℓ(a)/(m-a) + #badUp(u)/(m-a) + #midExc(u)/C(m-a,2)]`. -/
theorem short_gaps (C : Finset (Finset α)) (lab : Finset α → Option α) {lo H : ℕ} (ℓ : ℕ → ℕ)
    (hlab : ∀ u ∈ C, ∀ y, lab u = some y → y ∉ u)
    (hℓ : ∀ a ∈ Icc lo H, 0 < ℓ a ∧ a + ℓ a ≤ Fintype.card α ∧ a + 2 ≤ Fintype.card α ∧
      2 * ℓ a ≤ Fintype.card α - a) :
    ∑ a ∈ Icc lo H, (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
        pre τ a ∈ C ∧ ∃ i ∈ Ioc a (a + ℓ a), pre τ i ∈ C)) : ℝ) ≤
      ∑ a ∈ Icc lo H, ∑ u ∈ C.filter (fun u => #u = a),
        (((ℓ a : ℕ) : ℝ) / ((Fintype.card α - a : ℕ) : ℝ) +
          (#(badUp C lab u) : ℝ) / ((Fintype.card α - a : ℕ) : ℝ) +
          (#(midExc C lab u) : ℝ) / (((Fintype.card α - a).choose 2 : ℕ) : ℝ)) *
        #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a = u)) := by
  apply sum_le_sum
  intro a ha
  obtain ⟨hℓ0, hℓm, ha2, hhalf⟩ := hℓ a ha
  have hmaps : ∀ τ ∈ univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
      pre τ a ∈ C ∧ ∃ i ∈ Ioc a (a + ℓ a), pre τ i ∈ C), pre τ a ∈ C.filter (fun u => #u = a) := by
    intro τ hτ
    rw [mem_filter] at hτ
    simp only [mem_filter]
    exact ⟨hτ.2.1, card_pre τ (by omega)⟩
  rw [card_eq_sum_card_fiberwise hmaps]
  push_cast
  apply sum_le_sum
  intro u hu
  simp only [mem_filter] at hu
  have hrp := restart_prob C lab (u := u) (a := a) (H := a + ℓ a) hu.2 (hlab u hu.1) (by omega)
    hℓm ha2 (by omega)
  rw [show a + ℓ a - a = ℓ a by omega] at hrp
  have hfib : (univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
      pre τ a ∈ C ∧ ∃ i ∈ Ioc a (a + ℓ a), pre τ i ∈ C)).filter (fun τ => pre τ a = u) =
      univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
        pre τ a = u ∧ ∃ i ∈ Ioc a (a + ℓ a), pre τ i ∈ C) := by
    rw [filter_filter]; apply filter_congr; intro τ _
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
    · rintro ⟨h3, h2⟩; exact ⟨⟨h3 ▸ hu.1, h2⟩, h3⟩
  rw [hfib]
  exact hrp

/-! ## The chain identity (C1) -/

/-- **Live densities (C1).** `P(X_t ∈ C) = |C_t| / C(m, t)`, so `Σ_t ρ_t = Σ_t |C_t| / C(m,t)`. -/
theorem live_density (C : Finset (Finset α)) {t : ℕ} (ht : t ≤ Fintype.card α) :
    (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t ∈ C)) : ℝ) /
      ((Fintype.card α)! : ℝ) =
      (#(C.filter (fun u => #u = t)) : ℝ) / ((Fintype.card α).choose t : ℝ) := by
  have hmaps : ∀ τ ∈ univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t ∈ C),
      pre τ t ∈ C.filter (fun u => #u = t) := by
    intro τ hτ
    rw [mem_filter] at hτ
    simp only [mem_filter]
    exact ⟨hτ.2, card_pre τ ht⟩
  rw [card_eq_sum_card_fiberwise hmaps]
  have hterm : ∀ u ∈ C.filter (fun u => #u = t),
      #((univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t ∈ C)).filter
        (fun τ => pre τ t = u)) = t ! * (Fintype.card α - t)! := by
    intro u hu
    simp only [mem_filter] at hu
    rw [filter_filter, ← level_count hu.2]
    congr 1; apply filter_congr; intro τ _
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro h; exact ⟨h ▸ hu.1, h⟩
  rw [sum_congr rfl hterm, sum_const, smul_eq_mul]
  have hc := Nat.choose_mul_factorial_mul_factorial ht
  have hc' : ((Fintype.card α).choose t : ℝ) * (t ! : ℝ) * ((Fintype.card α - t)! : ℝ) =
      ((Fintype.card α)! : ℝ) := by exact_mod_cast hc
  have h1 : (0:ℝ) < ((Fintype.card α).choose t : ℝ) := by exact_mod_cast Nat.choose_pos ht
  have h2 : (0:ℝ) < (t ! : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h3 : (0:ℝ) < ((Fintype.card α - t)! : ℝ) := by exact_mod_cast Nat.factorial_pos _
  push_cast
  rw [← hc']
  field_simp

/-- **The chain identity (C1), pathwise part.** On every chain, the number of live heights equals the
indicator of at least one live height plus the number of gaps (consecutive pairs of live heights). -/
lemma live_count_split (S : Finset ℕ) : #S = (if S.Nonempty then 1 else 0) + (#S - 1) := by
  split_ifs with h
  · have := card_pos.mpr h; omega
  · rw [not_nonempty_iff_eq_empty.mp h]; simp

end PoolChain

