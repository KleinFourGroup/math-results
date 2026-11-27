import ClosureSystems.DyadFinal

/-!
# Proposition V on the chain model, finite form

Proposition V of notes/one_log_blueprint.md bounds the expected number of gaps of a pool on a uniform
maximal chain. This file assembles the Lean pieces into one finite statement (`propV_finite`): every
probabilistic step is formal, and what is left is arithmetic on the explicit terms (C11 of the blueprint).

* `path_split` / `gap_split` (C1, C3 bookkeeping): on each chain, the live heights in `[lo, H]` number at
  most `1 +` (short starts) `+ Σ_k` (dyad tops). A gap `a < t` is short when `t ≤ a + ℓ(a)`; a long gap must
  have its top in a dyad `k` with `a ≤ a₀(k)` (`hcov`).
* `bad_cover`: the bad-edge event of a dyad level is covered by the edge events
  `X_{|u|} = u, q ∪ {x(u)} ⊆ X_t, X_t live` (far protection puts `x(u)` in `X_t`).
* `edges_all_dyads` (C10): one bad edge is charged once across all dyads. If the dyad weights are at most
  `Γ m / z(t)²` with `t - lo ≤ 2 z(t)` and the dyads are disjoint, the total is at most
  `Γ Σ_{u ∈ C} Σ_{q ∈ badUp u} P(X_{|u|} = u) 4m/((m-|u|)(m-|u|-1)(1-r))`.
* `propV_finite`: `Σ_τ N_gap(τ) ≤ shortSum + Σ_k dyadMain(k) + Γ edgeSum`, all counts over the `m!`
  orderings.
-/

open Finset
open scoped Nat

namespace PropV

open ChainModel PoolChain PivotCut PivotPool DyadBound PsiSplit PivotGlue DyadFinal

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ## The terms -/

/-- `Σ_{a ≤ b} Σ_{u ∈ C_a} #{X_a = u} (b-a)/(m-a)`: labels acquired by height `b` (C9 item 3). -/
noncomputable def labSum (C : Finset (Finset α)) (b : ℕ) : ℝ :=
  ∑ a ∈ Finset.Icc (0:ℕ) b, ∑ u ∈ C.filter (fun u => #u = a),
    (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a = u)) : ℝ) *
      (((b - a : ℕ) : ℝ) / ((Fintype.card α - a : ℕ) : ℝ))

/-- `Σ_{a ≤ b} Σ_{u ∈ C_a} |midExc u| (b-a)₂/(m-a)₂ #{X_a = u}`: mid exceptions (C9 item 5). -/
noncomputable def midSum (C : Finset (Finset α)) (lab : Finset α → Option α) (b : ℕ) : ℝ :=
  ∑ a ∈ Finset.Icc (0:ℕ) b, ∑ u ∈ C.filter (fun u => #u = a),
    (#(midExc C lab u) : ℝ) *
      ((((b - a).descFactorial 2 : ℕ) : ℝ) / (((Fintype.card α - a).descFactorial 2 : ℕ) : ℝ)) *
      #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a = u))

/-- Orderings with no live height in `[0, H]` (`m! p₀`). -/
noncomputable def noLive (C : Finset (Finset α)) (H : ℕ) : ℝ :=
  #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => ∀ i ∈ Finset.Icc (0:ℕ) H, pre τ i ∉ C))

/-- The decoupled part of one dyad (`DyadFinal.dyad_final` without the bad-edge part). -/
noncomputable def dyadMain (C : Finset (Finset α)) (lab : Finset α → Option α) (H b s R t₁ t₂ : ℕ)
    (Js : Finset ℕ) (r μ ε : ℝ) : ℝ :=
  2 * ∑ t ∈ Icc t₁ t₂, (8 * ((t - b : ℕ) / (t : ℝ)) + ε * μ) *
      #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ t ∈ C)) +
    2 * (16 / (ε * μ)) * (
      ((t₂ - b - 1 + s : ℕ) / (s : ℝ)) *
        ((((t₂ - b : ℕ) : ℝ) / ((Fintype.card α - b : ℕ) : ℝ)) / (1 - r)) *
        (((R + #Js : ℝ) / #Js) * (2 * noLive C H) + ((R + #Js : ℝ) / #Js) * labSum C b +
          ((R + #Js : ℝ) / #Js + 1) * midSum C lab b) +
      (((t₂ - b - 1 + s : ℕ) / (s : ℝ)) * ((R + #Js : ℝ) / #Js + 1) + 1) *
        (2 * (((t₂ - b : ℕ) : ℝ) / ((Fintype.card α - b : ℕ) : ℝ)) ^ 2 / (1 - r)) *
        ((Fintype.card α)! : ℝ))

/-- The weight of the bad-edge part of one dyad: `2 (16/(εμ)) K (ρ + 1)`. -/
noncomputable def dyadW (b s R t₂ : ℕ) (Js : Finset ℕ) (μ ε : ℝ) : ℝ :=
  2 * (16 / (ε * μ)) * (((t₂ - b - 1 + s : ℕ) / (s : ℝ)) * ((R + #Js : ℝ) / #Js + 1))

/-- Short gaps (C3): `Σ_a Σ_{u ∈ C_a} #{X_a = u} (ℓ(a)/(m-a) + |badUp u|/(m-a) + |midExc u|/C(m-a,2))`. -/
noncomputable def shortSum (C : Finset (Finset α)) (lab : Finset α → Option α) (lo H : ℕ)
    (ℓ : ℕ → ℕ) : ℝ :=
  ∑ a ∈ Icc lo H, ∑ u ∈ C.filter (fun u => #u = a),
    (((ℓ a : ℕ) : ℝ) / ((Fintype.card α - a : ℕ) : ℝ) +
      (#(badUp C lab u) : ℝ) / ((Fintype.card α - a : ℕ) : ℝ) +
      (#(midExc C lab u) : ℝ) / (((Fintype.card α - a).choose 2 : ℕ) : ℝ)) *
    #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ a = u))

/-- Bad edges, each charged once (C10): `Σ_{u ∈ C} Σ_{q ∈ badUp u} #{X_{|u|} = u} 4m/((m-|u|)₂ (1-r))`. -/
noncomputable def edgeSum (C : Finset (Finset α)) (lab : Finset α → Option α) (r : ℝ) : ℝ :=
  ∑ u ∈ C, ∑ q ∈ badUp C lab u,
    (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ #u = u)) : ℝ) *
      (4 * (Fintype.card α : ℝ) / (((Fintype.card α - #u).descFactorial 2 : ℕ) : ℝ) / (1 - r))

/-! ## The pathwise gap split (C1, C3) -/

/-- Double counting. -/
lemma swap_count {β γ : Type*} [Fintype β] (A : Finset γ) (P : β → γ → Prop)
    [∀ x y, Decidable (P x y)] :
    ∑ x : β, #(A.filter (P x)) = ∑ a ∈ A, #(univ.filter (fun x => P x a)) := by
  simp only [card_filter]
  exact sum_comm

/-- **On one chain.** The live heights `S` number at most `1 + #(short starts) + Σ_k |L_k|`, provided the
top of every long gap (consecutive `a < t` in `S` with `t > a + ℓ(a)`) lies in some `L_k`. -/
lemma path_split (S : Finset ℕ) (ℓ : ℕ → ℕ) {κ : Type*} (D : Finset κ) (L : κ → Finset ℕ)
    (hcov : ∀ a ∈ S, ∀ t ∈ S, a < t → (∀ c ∈ S, c < t → c ≤ a) → a + ℓ a < t → ∃ k ∈ D, t ∈ L k) :
    #S ≤ 1 + #(S.filter (fun a => ∃ i ∈ S, a < i ∧ i ≤ a + ℓ a)) + ∑ k ∈ D, #(L k) := by
  classical
  set S' := S.filter (fun t => ∃ a ∈ S, a < t) with hS'
  have h1 : #(S.filter (fun t => ¬ ∃ a ∈ S, a < t)) ≤ 1 := by
    rw [card_le_one]
    intro t ht t' ht'
    rw [mem_filter] at ht ht'
    rcases lt_trichotomy t t' with h | h | h
    · exact absurd ⟨t, ht.1, h⟩ ht'.2
    · exact h
    · exact absurd ⟨t', ht'.1, h⟩ ht.2
  have h2 := card_filter_add_card_filter_not (s := S) (fun t => ∃ a ∈ S, a < t)
  rw [← hS'] at h2
  obtain ⟨pred, hpred_def⟩ : ∃ f : ℕ → ℕ, f = fun t => (S.filter (· < t)).sup id := ⟨_, rfl⟩
  have hpred : ∀ t ∈ S', pred t ∈ S ∧ pred t < t ∧ ∀ c ∈ S, c < t → c ≤ pred t := by
    intro t ht
    rw [hS', mem_filter] at ht
    obtain ⟨a, ha, hat⟩ := ht.2
    have hne : (S.filter (· < t)).Nonempty := ⟨a, mem_filter.mpr ⟨ha, hat⟩⟩
    obtain ⟨i, hi, hieq⟩ := exists_mem_eq_sup _ hne id
    rw [mem_filter] at hi
    have hpt : pred t = i := by rw [hpred_def]; exact hieq
    refine ⟨hpt ▸ hi.1, hpt ▸ hi.2, ?_⟩
    intro c hc hct
    rw [hpred_def]
    exact le_sup (f := id) (mem_filter.mpr ⟨hc, hct⟩)
  set Ss := S'.filter (fun t => t ≤ pred t + ℓ (pred t)) with hSs
  set Sl := S'.filter (fun t => ¬ t ≤ pred t + ℓ (pred t)) with hSl
  have h3 := card_filter_add_card_filter_not (s := S') (fun t => t ≤ pred t + ℓ (pred t))
  rw [← hSs, ← hSl] at h3
  have h4 : #Ss ≤ #(S.filter (fun a => ∃ i ∈ S, a < i ∧ i ≤ a + ℓ a)) := by
    apply card_le_card_of_injOn pred
    · intro t ht
      rw [mem_coe, hSs, mem_filter] at ht
      obtain ⟨hp1, hp2, _⟩ := hpred t ht.1
      rw [mem_coe, mem_filter]
      exact ⟨hp1, t, (mem_filter.mp ht.1).1, hp2, ht.2⟩
    · intro t ht t' ht' heq
      rw [mem_coe, hSs, mem_filter] at ht ht'
      obtain ⟨_, hp2, hp3⟩ := hpred t ht.1
      obtain ⟨_, hp2', hp3'⟩ := hpred t' ht'.1
      have htS := (mem_filter.mp ht.1).1
      have htS' := (mem_filter.mp ht'.1).1
      rcases lt_trichotomy t t' with h | h | h
      · have := hp3' t htS h; rw [← heq] at this; omega
      · exact h
      · have := hp3 t' htS' h; rw [heq] at this; omega
  have h5 : #Sl ≤ ∑ k ∈ D, #(L k) := by
    refine (card_le_card ?_).trans card_biUnion_le
    intro t ht
    rw [hSl, mem_filter] at ht
    obtain ⟨hp1, hp2, hp3⟩ := hpred t ht.1
    have htS : t ∈ S := (mem_filter.mp ht.1).1
    obtain ⟨k, hk, htk⟩ := hcov (pred t) hp1 t htS hp2 hp3 (by omega)
    exact mem_biUnion.mpr ⟨k, hk, htk⟩
  omega

/-- **The gap split, summed over chains.** -/
theorem gap_split (C : Finset (Finset α)) {lo H : ℕ} (ℓ : ℕ → ℕ) {κ : Type*} (D : Finset κ)
    (t₁ t₂ a₀ : κ → ℕ)
    (hcov : ∀ a t, lo ≤ a → a < t → t ≤ H → a + ℓ a < t →
      ∃ k ∈ D, t₁ k ≤ t ∧ t ≤ t₂ k ∧ a ≤ a₀ k) :
    ∑ τ : α ≃ Fin (Fintype.card α), ((#((Icc lo H).filter (fun i => pre τ i ∈ C)) - 1 : ℕ) : ℝ) ≤
      ∑ a ∈ Icc lo H, (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
          pre τ a ∈ C ∧ ∃ i ∈ Ioc a (a + ℓ a), pre τ i ∈ C)) : ℝ) +
      ∑ k ∈ D, ∑ t ∈ Icc (t₁ k) (t₂ k), (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
          pre τ t ∈ C ∧ ∃ a ∈ Icc lo (a₀ k), pre τ a ∈ C)) : ℝ) := by
  have hpath : ∀ τ : α ≃ Fin (Fintype.card α),
      #((Icc lo H).filter (fun i => pre τ i ∈ C)) - 1 ≤
        #((Icc lo H).filter (fun a => pre τ a ∈ C ∧ ∃ i ∈ Ioc a (a + ℓ a), pre τ i ∈ C)) +
        ∑ k ∈ D, #((Icc (t₁ k) (t₂ k)).filter (fun t =>
          pre τ t ∈ C ∧ ∃ a ∈ Icc lo (a₀ k), pre τ a ∈ C)) := by
    intro τ
    set S := (Icc lo H).filter (fun i => pre τ i ∈ C) with hS
    have hp := path_split S ℓ D (fun k => (Icc (t₁ k) (t₂ k)).filter (fun t =>
      pre τ t ∈ C ∧ ∃ a ∈ Icc lo (a₀ k), pre τ a ∈ C)) (by
        intro a ha t ht hat _ hlong
        rw [hS, mem_filter] at ha ht
        obtain ⟨k, hk, h1, h2, h3⟩ := hcov a t (mem_Icc.mp ha.1).1 hat (mem_Icc.mp ht.1).2 hlong
        refine ⟨k, hk, ?_⟩
        rw [mem_filter]
        exact ⟨mem_Icc.mpr ⟨h1, h2⟩, ht.2, a, mem_Icc.mpr ⟨(mem_Icc.mp ha.1).1, h3⟩, ha.2⟩)
    have hsh : #(S.filter (fun a => ∃ i ∈ S, a < i ∧ i ≤ a + ℓ a)) ≤
        #((Icc lo H).filter (fun a => pre τ a ∈ C ∧ ∃ i ∈ Ioc a (a + ℓ a), pre τ i ∈ C)) := by
      apply card_le_card
      intro a ha
      rw [mem_filter] at ha ⊢
      obtain ⟨haS, i, hiS, hai, hil⟩ := ha
      rw [hS, mem_filter] at haS hiS
      exact ⟨haS.1, haS.2, i, mem_Ioc.mpr ⟨hai, hil⟩, hiS.2⟩
    omega
  have hnat := sum_le_sum (fun τ (_ : τ ∈ (univ : Finset (α ≃ Fin (Fintype.card α)))) => hpath τ)
  rw [sum_add_distrib, sum_comm (s := univ) (t := D)] at hnat
  rw [swap_count (Icc lo H) (fun τ a => pre τ a ∈ C ∧ ∃ i ∈ Ioc a (a + ℓ a), pre τ i ∈ C)] at hnat
  rw [sum_congr rfl (fun k _ => swap_count (Icc (t₁ k) (t₂ k))
    (fun τ t => pre τ t ∈ C ∧ ∃ a ∈ Icc lo (a₀ k), pre τ a ∈ C))] at hnat
  exact_mod_cast hnat

/-! ## Bad edges (C10) -/

/-- The bad-edge event at a level `t` of a dyad is covered by the edge events. -/
lemma bad_cover (C : Finset (Finset α)) (lab : Finset α → Option α) {b t : ℕ} (hbt : b ≤ t)
    (htm : t ≤ Fintype.card α)
    (hP1t : ∀ q ∈ C, #q = t → ∀ u ∈ C, #u ≤ b → u ⊆ q → ∃ y, lab u = some y ∧ y ∈ q) :
    (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
        (∃ i ∈ Finset.Icc (0:ℕ) b, pre τ i ∈ C ∧ ∃ q ∈ badUp C lab (pre τ i), q ⊆ pre τ b) ∧
        pre τ t ∈ C)) : ℝ) ≤
      ∑ u ∈ C.filter (fun u => #u ≤ b), ∑ q ∈ badUp C lab u,
        (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
          pre τ #u = u ∧ (∃ y, lab u = some y ∧ insert y q ⊆ pre τ t) ∧ pre τ t ∈ C)) : ℝ) := by
  have hsub : univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
      (∃ i ∈ Finset.Icc (0:ℕ) b, pre τ i ∈ C ∧ ∃ q ∈ badUp C lab (pre τ i), q ⊆ pre τ b) ∧
        pre τ t ∈ C) ⊆
      (C.filter (fun u => #u ≤ b)).biUnion (fun u => (badUp C lab u).biUnion (fun q =>
        univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
          pre τ #u = u ∧ (∃ y, lab u = some y ∧ insert y q ⊆ pre τ t) ∧ pre τ t ∈ C))) := by
    intro τ hτ
    simp only [mem_filter, mem_univ, true_and] at hτ
    obtain ⟨⟨i, hi, hiC, q, hq, hqb⟩, htC⟩ := hτ
    have hib := (mem_Icc.mp hi).2
    have hci : #(pre τ i) = i := card_pre τ (by omega)
    have hct : #(pre τ t) = t := card_pre τ htm
    have hbt' : pre τ b ⊆ pre τ t := PoolChain.pre_mono τ hbt
    obtain ⟨y, hy, hyt⟩ := hP1t (pre τ t) htC hct (pre τ i) hiC (by omega)
      ((PoolChain.pre_mono τ hib).trans hbt')
    simp only [mem_biUnion, mem_filter, mem_univ, true_and]
    exact ⟨pre τ i, ⟨hiC, by omega⟩, q, hq, by rw [hci], ⟨y, hy, insert_subset hyt (hqb.trans hbt')⟩,
      htC⟩
  have := (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum (fun u _ => card_biUnion_le)))
  exact_mod_cast this

/-- **C10 across all dyads.** -/
theorem edges_all_dyads (C : Finset (Finset α)) (lab : Finset α → Option α) {lo H : ℕ}
    (hH : H ≤ Fintype.card α) (hClo : ∀ u ∈ C, lo ≤ #u)
    (hlab : ∀ u ∈ C, ∀ y, lab u = some y → y ∉ u)
    {κ : Type*} (D : Finset κ) (b t₁ t₂ : κ → ℕ) (w : κ → ℝ) (zf : ℕ → ℕ) {Γ r : ℝ} (hΓ : 0 ≤ Γ)
    (hr : r < 1)
    (hdisj : (D : Set κ).PairwiseDisjoint (fun k => Icc (t₁ k) (t₂ k)))
    (hdy : ∀ k ∈ D, b k + 3 ≤ t₁ k ∧ t₂ k ≤ H ∧ 0 ≤ w k)
    (hw : ∀ k ∈ D, ∀ t ∈ Icc (t₁ k) (t₂ k), w k ≤ Γ * ((Fintype.card α : ℝ) / (zf t : ℝ) ^ 2))
    (hzf : ∀ t ∈ Icc lo H, 0 < zf t ∧ t - lo ≤ 2 * zf t)
    (hret : ∀ q ∈ C,
      (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
          pre τ #q = q ∧ ∃ i ∈ Ioc #q H, pre τ i ∈ C)) : ℝ) ≤
        r * #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ #q = q))) :
    ∑ k ∈ D, w k * ∑ t ∈ Icc (t₁ k) (t₂ k), ∑ u ∈ C.filter (fun u => #u ≤ b k), ∑ q ∈ badUp C lab u,
        (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
          pre τ #u = u ∧ (∃ y, lab u = some y ∧ insert y q ⊆ pre τ t) ∧ pre τ t ∈ C)) : ℝ) ≤
      Γ * edgeSum C lab r := by
  set E : Finset α → Finset α → ℕ → ℝ := fun u q t =>
    (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
      pre τ #u = u ∧ (∃ y, lab u = some y ∧ insert y q ⊆ pre τ t) ∧ pre τ t ∈ C)) : ℝ) with hE
  have hE0 : ∀ u q t, 0 ≤ E u q t := fun _ _ _ => Nat.cast_nonneg _
  -- move the dyad sum inside
  have hstep1 : ∑ k ∈ D, w k * ∑ t ∈ Icc (t₁ k) (t₂ k), ∑ u ∈ C.filter (fun u => #u ≤ b k),
      ∑ q ∈ badUp C lab u, E u q t =
      ∑ u ∈ C, ∑ q ∈ badUp C lab u, ∑ k ∈ D.filter (fun k => #u ≤ b k),
        ∑ t ∈ Icc (t₁ k) (t₂ k), w k * E u q t := by
    simp only [mul_sum]
    rw [sum_congr rfl (fun k _ => sum_comm)]
    rw [sum_comm' (t' := C) (s' := fun u => D.filter (fun k => #u ≤ b k))
      (by intro k u; simp only [mem_filter]; tauto)]
    apply sum_congr rfl; intro u _
    rw [sum_congr rfl (fun k _ => sum_comm), sum_comm]
  rw [hstep1, edgeSum, mul_sum]
  apply sum_le_sum; intro u hu
  rw [mul_sum]
  apply sum_le_sum; intro q hq
  -- the edge (u, q)
  have hqexc : q ∈ exc C lab u ∧ #q = #u + 1 := by
    unfold badUp at hq; rw [mem_filter] at hq; exact hq
  have hqC : q ∈ C ∧ u ⊂ q ∧ ∀ y, lab u = some y → y ∉ q := by
    have := hqexc.1; unfold exc at this; rw [mem_filter] at this; exact this
  have hUa : (0:ℝ) < #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ #u = u)) := by
    rw [level_count rfl]; push_cast; positivity
  -- weights at most Γ m / zf(t)², dyads disjoint, all inside [a + 2, H]
  have hstep2 : ∑ k ∈ D.filter (fun k => #u ≤ b k), ∑ t ∈ Icc (t₁ k) (t₂ k), w k * E u q t ≤
      Γ * ∑ t ∈ Icc (#u + 2) H, (Fintype.card α : ℝ) / (zf t : ℝ) ^ 2 * E u q t := by
    have hdisj' : ((D.filter (fun k => #u ≤ b k) : Finset κ) : Set κ).PairwiseDisjoint
        (fun k => Icc (t₁ k) (t₂ k)) := hdisj.subset (by intro k hk; exact (mem_filter.mp hk).1)
    calc ∑ k ∈ D.filter (fun k => #u ≤ b k), ∑ t ∈ Icc (t₁ k) (t₂ k), w k * E u q t
        ≤ ∑ k ∈ D.filter (fun k => #u ≤ b k), ∑ t ∈ Icc (t₁ k) (t₂ k),
            Γ * ((Fintype.card α : ℝ) / (zf t : ℝ) ^ 2 * E u q t) := by
          apply sum_le_sum; intro k hk; apply sum_le_sum; intro t ht
          have := hw k (mem_filter.mp hk).1 t ht
          calc w k * E u q t ≤ Γ * ((Fintype.card α : ℝ) / (zf t : ℝ) ^ 2) * E u q t :=
                mul_le_mul_of_nonneg_right this (hE0 u q t)
            _ = Γ * ((Fintype.card α : ℝ) / (zf t : ℝ) ^ 2 * E u q t) := by ring
      _ = ∑ t ∈ (D.filter (fun k => #u ≤ b k)).biUnion (fun k => Icc (t₁ k) (t₂ k)),
            Γ * ((Fintype.card α : ℝ) / (zf t : ℝ) ^ 2 * E u q t) := (sum_biUnion hdisj').symm
      _ ≤ ∑ t ∈ Icc (#u + 2) H, Γ * ((Fintype.card α : ℝ) / (zf t : ℝ) ^ 2 * E u q t) := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro t ht
            rw [mem_biUnion] at ht
            obtain ⟨k, hk, htk⟩ := ht
            rw [mem_filter] at hk
            obtain ⟨h1, h2, _⟩ := hdy k hk.1
            rw [mem_Icc] at htk ⊢
            omega
          · intro t _ _
            exact mul_nonneg hΓ (mul_nonneg (by positivity) (hE0 u q t))
      _ = Γ * ∑ t ∈ Icc (#u + 2) H, (Fintype.card α : ℝ) / (zf t : ℝ) ^ 2 * E u q t := by
          rw [mul_sum]
  refine hstep2.trans ?_
  apply mul_le_mul_of_nonneg_left _ hΓ
  -- the edge charge
  rcases hlu : lab u with _ | y
  · -- unlabelled: no edge event
    have : ∀ t, E u q t = 0 := by
      intro t; rw [hE]; simp only [hlu]; simp
    simp only [this, mul_zero, sum_const_zero]
    have : (0:ℝ) ≤ 4 * (Fintype.card α : ℝ) / (((Fintype.card α - #u).descFactorial 2 : ℕ) : ℝ) /
        (1 - r) := div_nonneg (by positivity) (by linarith)
    exact mul_nonneg hUa.le this
  · have hyq : y ∉ q := hqC.2.2 y hlu
    have hS : #(insert y q) = #u + 2 := by rw [card_insert_of_notMem hyq, hqexc.2]
    have huS : u ⊆ insert y q := hqC.2.1.subset.trans (subset_insert y q)
    have hEq : ∀ t, E u q t = (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
        pre τ #u = u ∧ insert y q ⊆ pre τ t ∧ pre τ t ∈ C)) : ℝ) := by
      intro t; rw [hE]; simp only [hlu, Option.some.injEq, exists_eq_left']
    have hec := edge_charge_dyadic C (a := #u) (lo := #u + 2) (H := H) huS rfl hS le_rfl hH zf
      (fun t ht => by
        obtain ⟨h0, h1⟩ := hzf t (mem_Icc.mpr ⟨(hClo u hu).trans (by have := (mem_Icc.mp ht).1; omega),
          (mem_Icc.mp ht).2⟩)
        exact ⟨h0, by have := hClo u hu; omega⟩) hr
      (fun q' hq' _ _ => hret q' hq')
    simp only [hEq]
    have hsum : ∑ t ∈ Icc (#u + 2) H, (Fintype.card α : ℝ) / (zf t : ℝ) ^ 2 *
        (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
          pre τ #u = u ∧ insert y q ⊆ pre τ t ∧ pre τ t ∈ C)) : ℝ) =
        (∑ t ∈ Icc (#u + 2) H, (Fintype.card α : ℝ) / (zf t : ℝ) ^ 2 *
          ((#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
            pre τ #u = u ∧ insert y q ⊆ pre τ t ∧ pre τ t ∈ C)) : ℝ) /
          #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ #u = u)))) *
        #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ #u = u)) := by
      rw [sum_mul]; apply sum_congr rfl; intro t _; field_simp
    rw [hsum, mul_comm]
    exact mul_le_mul_of_nonneg_left hec hUa.le

/-! ## Proposition V, finite form -/

/-- **One dyad, split into its decoupled part and its bad edges.** -/
theorem dyad_split (C : Finset (Finset α)) (lab : Finset α → Option α) {lo a₀ b s R t₁ t₂ H Ex G : ℕ}
    (hbt : b < t₁) (ht12 : t₁ ≤ t₂) (ht₂H : t₂ ≤ H) (hH : H ≤ Fintype.card α)
    (hd : 3 ≤ t₁ - b) (hs : 1 ≤ s) (hRa : R + a₀ ≤ b) (h2b : 2 * b ≤ t₁ + lo)
    (hsmall : 2 * ((H - b) + Ex) ≤ Fintype.card α - b) (hG : G ≤ t₁ - b)
    (Js : Finset ℕ) (hJs : Js ⊆ Icc s R) (hJne : Js.Nonempty)
    (hlab : ∀ u ∈ C, ∀ y, lab u = some y → y ∉ u)
    (hExc : ∀ u ∈ C, #(exc C lab u) ≤ Ex)
    (hP1 : ∀ u ∈ C, ∀ q ∈ C, u ⊆ q → #u + G ≤ #q → ∃ y, lab u = some y ∧ y ∈ q)
    {r : ℝ} (hr : r < 1)
    (hret : ∀ u ∈ C,
      (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
          pre τ #u = u ∧ ∃ i ∈ Ioc #u H, pre τ i ∈ C)) : ℝ) ≤
        r * #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ #u = u)))
    {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε) :
    ∑ t ∈ Icc t₁ t₂, (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
        pre τ t ∈ C ∧ ∃ a ∈ Icc lo a₀, pre τ a ∈ C)) : ℝ) ≤
      dyadMain C lab H b s R t₁ t₂ Js r μ ε + dyadW b s R t₂ Js μ ε *
        ∑ t ∈ Icc t₁ t₂, ∑ u ∈ C.filter (fun u => #u ≤ b), ∑ q ∈ badUp C lab u,
          (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
            pre τ #u = u ∧ (∃ y, lab u = some y ∧ insert y q ⊆ pre τ t) ∧ pre τ t ∈ C)) : ℝ) := by
  have hret' : ∀ u ∈ C, t₁ ≤ #u → #u ≤ t₂ →
      (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
          pre τ #u = u ∧ ∃ i ∈ Ioc #u t₂, pre τ i ∈ C)) : ℝ) ≤
        r * #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ #u = u)) := by
    intro u hu _ _
    refine le_trans ?_ (hret u hu)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro τ hτ
    simp only [mem_filter, mem_univ, true_and] at hτ ⊢
    obtain ⟨h1, i, hi, hiC⟩ := hτ
    exact ⟨h1, i, mem_Ioc.mpr ⟨(mem_Ioc.mp hi).1, (mem_Ioc.mp hi).2.trans ht₂H⟩, hiC⟩
  have hP1d : ∀ q ∈ C, t₁ ≤ #q → #q ≤ t₂ → ∀ u ∈ C, #u ≤ b → u ⊆ q →
      ∃ y, lab u = some y ∧ y ∈ q ∧ y ∉ u := by
    intro q hq h1 _ u hu hub huq
    obtain ⟨y, hy, hyq⟩ := hP1 u hu q hq huq (by omega)
    exact ⟨y, hy, hyq, hlab u hu y hy⟩
  have hdf := dyad_final C lab (lo := lo) (a₀ := a₀) hbt ht12 ht₂H hH hd hs hRa h2b hsmall Js hJs hJne
    hlab hExc hP1d hr hret' hμ hε
  have hbc : ∑ t ∈ Icc t₁ t₂, (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
        (∃ i ∈ Finset.Icc (0:ℕ) b, pre τ i ∈ C ∧ ∃ q ∈ badUp C lab (pre τ i), q ⊆ pre τ b) ∧
        pre τ t ∈ C)) : ℝ) ≤
      ∑ t ∈ Icc t₁ t₂, ∑ u ∈ C.filter (fun u => #u ≤ b), ∑ q ∈ badUp C lab u,
          (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
            pre τ #u = u ∧ (∃ y, lab u = some y ∧ insert y q ⊆ pre τ t) ∧ pre τ t ∈ C)) : ℝ) := by
    apply sum_le_sum; intro t ht
    obtain ⟨ht1, ht2⟩ := mem_Icc.mp ht
    apply bad_cover C lab (by omega) (by omega)
    intro q hq hqt u hu hub huq
    exact hP1 u hu q hq huq (by omega)
  have hW0 : 0 ≤ 2 * (16 / (ε * μ)) *
      (((t₂ - b - 1 + s : ℕ) / (s : ℝ)) * ((R + #Js : ℝ) / #Js + 1)) := by
    positivity
  have hmul := mul_le_mul_of_nonneg_left hbc hW0
  unfold dyadMain dyadW labSum midSum noLive
  linarith

/-- **Proposition V, finite form.** Over the `m!` orderings, the gaps of a pool `C` on sizes `[lo, H]`
number at most `shortSum + Σ_k dyadMain(k) + Γ edgeSum`. Hypotheses: labels outside their sites, far
protection at distance `G`, at most `Ex` exceptions per site, return chance at most `r < 1`, short-gap
lengths `ℓ`, and dyads `k ∈ D` that cover every long gap, are disjoint, and have bad-edge weights at most
`Γ m / z(t)²` with `t - lo ≤ 2 z(t)`. -/
theorem propV_finite (C : Finset (Finset α)) (lab : Finset α → Option α) {lo H G Ex : ℕ}
    (hH : H ≤ Fintype.card α) (hC : ∀ u ∈ C, lo ≤ #u ∧ #u ≤ H)
    (hlab : ∀ u ∈ C, ∀ y, lab u = some y → y ∉ u)
    (hP1 : ∀ u ∈ C, ∀ q ∈ C, u ⊆ q → #u + G ≤ #q → ∃ y, lab u = some y ∧ y ∈ q)
    (hExc : ∀ u ∈ C, #(exc C lab u) ≤ Ex)
    {r : ℝ} (hr : r < 1)
    (hret : ∀ u ∈ C,
      (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
          pre τ #u = u ∧ ∃ i ∈ Ioc #u H, pre τ i ∈ C)) : ℝ) ≤
        r * #(univ.filter (fun τ : α ≃ Fin (Fintype.card α) => pre τ #u = u)))
    (ℓ : ℕ → ℕ)
    (hℓ : ∀ a ∈ Icc lo H, 0 < ℓ a ∧ a + ℓ a ≤ Fintype.card α ∧ a + 2 ≤ Fintype.card α ∧
      2 * ℓ a ≤ Fintype.card α - a)
    {κ : Type*} (D : Finset κ) (b s R t₁ t₂ a₀ : κ → ℕ) (Js : κ → Finset ℕ) (μ : κ → ℝ) {ε Γ : ℝ}
    (hε : 0 < ε) (hΓ : 0 ≤ Γ)
    (hdy : ∀ k ∈ D, b k < t₁ k ∧ t₁ k ≤ t₂ k ∧ t₂ k ≤ H ∧ 3 ≤ t₁ k - b k ∧ 1 ≤ s k ∧
      R k + a₀ k ≤ b k ∧ 2 * b k ≤ t₁ k + lo ∧ 2 * ((H - b k) + Ex) ≤ Fintype.card α - b k ∧
      G ≤ t₁ k - b k ∧ Js k ⊆ Icc (s k) (R k) ∧ (Js k).Nonempty ∧ 0 < μ k)
    (hcov : ∀ a t, lo ≤ a → a < t → t ≤ H → a + ℓ a < t →
      ∃ k ∈ D, t₁ k ≤ t ∧ t ≤ t₂ k ∧ a ≤ a₀ k)
    (hdisj : (D : Set κ).PairwiseDisjoint (fun k => Icc (t₁ k) (t₂ k)))
    (zf : ℕ → ℕ) (hzf : ∀ t ∈ Icc lo H, 0 < zf t ∧ t - lo ≤ 2 * zf t)
    (hw : ∀ k ∈ D, ∀ t ∈ Icc (t₁ k) (t₂ k),
      dyadW (b k) (s k) (R k) (t₂ k) (Js k) (μ k) ε ≤ Γ * ((Fintype.card α : ℝ) / (zf t : ℝ) ^ 2)) :
    ∑ τ : α ≃ Fin (Fintype.card α), ((#((Icc lo H).filter (fun i => pre τ i ∈ C)) - 1 : ℕ) : ℝ) ≤
      shortSum C lab lo H ℓ +
        ∑ k ∈ D, dyadMain C lab H (b k) (s k) (R k) (t₁ k) (t₂ k) (Js k) r (μ k) ε +
        Γ * edgeSum C lab r := by
  have h1 := gap_split C (lo := lo) (H := H) ℓ D t₁ t₂ a₀ hcov
  have h2 : ∑ a ∈ Icc lo H, (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
      pre τ a ∈ C ∧ ∃ i ∈ Ioc a (a + ℓ a), pre τ i ∈ C)) : ℝ) ≤ shortSum C lab lo H ℓ := by
    unfold shortSum; exact short_gaps C lab ℓ hlab hℓ
  have h3 : ∀ k ∈ D, ∑ t ∈ Icc (t₁ k) (t₂ k), (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
        pre τ t ∈ C ∧ ∃ a ∈ Icc lo (a₀ k), pre τ a ∈ C)) : ℝ) ≤
      dyadMain C lab H (b k) (s k) (R k) (t₁ k) (t₂ k) (Js k) r (μ k) ε +
        dyadW (b k) (s k) (R k) (t₂ k) (Js k) (μ k) ε *
        ∑ t ∈ Icc (t₁ k) (t₂ k), ∑ u ∈ C.filter (fun u => #u ≤ b k), ∑ q ∈ badUp C lab u,
          (#(univ.filter (fun τ : α ≃ Fin (Fintype.card α) =>
            pre τ #u = u ∧ (∃ y, lab u = some y ∧ insert y q ⊆ pre τ t) ∧ pre τ t ∈ C)) : ℝ) := by
    intro k hk
    obtain ⟨hbt, ht12, ht₂H, hd, hs, hRa, h2b, hsmall, hG, hJs, hJne, hμ⟩ := hdy k hk
    exact dyad_split C lab hbt ht12 ht₂H hH hd hs hRa h2b hsmall hG (Js k) hJs hJne hlab hExc hP1 hr
      hret hμ hε
  have h4 := edges_all_dyads C lab hH (fun u hu => (hC u hu).1) hlab D b t₁ t₂
    (fun k => dyadW (b k) (s k) (R k) (t₂ k) (Js k) (μ k) ε) zf hΓ hr hdisj
    (fun k hk => by
      obtain ⟨hbt, ht12, ht₂H, hd, hs, hRa, h2b, hsmall, hG, hJs, hJne, hμ⟩ := hdy k hk
      refine ⟨by omega, ht₂H, ?_⟩
      unfold dyadW; positivity)
    hw hzf hret
  have h5 := add_le_add h2 (sum_le_sum h3)
  rw [sum_add_distrib] at h5
  linarith [h1, h4, h5]

end PropV


