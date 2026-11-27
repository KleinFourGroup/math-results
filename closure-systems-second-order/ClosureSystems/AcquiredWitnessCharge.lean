import ClosureSystems.WitnessVarianceTail

/-!
# An acquired source label and a different outstanding pivot label

For a visited live source u fix its outside label x. Test every later dyadic
pivot for x already acquired and a nonempty outstanding witness set. Move x
to the extended start u∪{x}. On that same lifted start pay the first outstanding
witness, regardless of changes at later pivots. The first acquisition provides
one factor z/(m−a), and the stopped charge provides the other.
-/
open Finset ChainModel StoppedDyadCharge AcquiredPointLift ChangingWitnesses WitnessVarianceTail
open scoped Classical
namespace AcquiredWitnessCharge
variable {α : Type*} [Fintype α] [DecidableEq α]

def after (B : Band α) (a : ℕ) : Band α where
  pivots := B.pivots.filter (a < ·)
  ts := B.ts.filter (fun t => a < B.b t)
  b := B.b
  z := B.z
  H := B.H
  L := B.L
  q := B.q
  qpos := B.qpos
  room := B.room
  denom := fun _ h => B.denom _ (mem_filter.mp h).1
  half := fun _ h => B.half _ (mem_filter.mp h).1
  times := fun t h => ⟨(B.times t (mem_filter.mp h).1).1,
    mem_filter.mpr ⟨(B.times t (mem_filter.mp h).1).2.1,(mem_filter.mp h).2⟩,
    (B.times t (mem_filter.mp h).1).2.2⟩
  scales := fun _ h => B.scales _ (mem_filter.mp h).1

def charged (C : Family α) (lab : Finset α → Option α) (B : Band α)
    (u : Finset α) (x : α) (t : ℕ) (τ : Ordering α) : Prop :=
  pre τ #u = u ∧ x ∈ pre τ (B.b t) ∧ pre τ t ∈ C ∧
    1 ≤ #(PivotPool.W C lab (pre τ (B.b t)))

theorem at_source (C : Family α) (lab : Finset α → Option α) (B : Band α)
    {u : Finset α} {x : α} (hx : x ∉ u) (hground : #u < Fintype.card α)
    (scale : ∀ t ∈ B.ts, #u < B.b t → B.b t - #u ≤ 2*B.z t)
    {r : ℝ} (hr : r < 1) (hret : ∀ a ∈ B.pivots, Returns C (a+1) B.H r)
    {F : ℕ} (hF : ∀ p ∈ C, #(PoolChain.midExc C lab p) ≤ F) :
    ∑ t ∈ (after B #u).ts, (Fintype.card α : ℝ) / (B.z t : ℝ)^2 *
        count (charged C lab B u x t) ≤
      count (fun τ => pre τ #u = u) * (2/((Fintype.card α - #u : ℕ) : ℝ)) *
        priceBound B r F 1 0 := by
  let a := #u
  let s := insert x u
  let G (f : Path α) := f (a+1) = s
  let massU := count (fun τ => pre τ a = u)
  let massS := count (fun τ => G (pre τ))
  have hU : 0 < massU := site_positive (v := u) rfl
  have hS : 0 < massS := site_positive (by dsimp [s,a]; rw [card_insert_of_notMem hx])
  have hm : 0 < ((Fintype.card α-a : ℕ) : ℝ) := by exact_mod_cast (show 0 < Fintype.card α-a by omega)
  have hG (b : ℕ) (hb : b ∈ (after B a).pivots) : Past G b := by
    have hlt := (mem_filter.mp hb).2
    exact fun f g e => by dsimp [G]; rw [e (a+1) (by omega)]
  have second := indicators C lab (after B a) G hG (e := 1) (d := 0) (by decide)
    (by decide) hr (fun b hb => hret b (mem_filter.mp hb).1) hF
  let K := massU * (2/((Fintype.card α-a : ℕ) : ℝ)) / massS
  have hK : 0 ≤ K := by unfold K; positivity
  have each (t : ℕ) (ht : t ∈ (after B a).ts) :
      (Fintype.card α : ℝ) / (B.z t : ℝ)^2 * count (charged C lab B u x t) ≤
      K*((Fintype.card α : ℝ) / (B.z t : ℝ) * count (Wanted C lab 1 G B.b t)) := by
    obtain ⟨hts,hab⟩ := mem_filter.mp ht
    obtain ⟨hH,hp,hgap⟩ := B.times t hts
    have hbt : B.b t ≤ t := by omega
    have hb := hbt.trans (hH.trans (show B.H ≤ Fintype.card α by have := B.room; omega))
    let Q (f : Path α) := f t ∈ C ∧ 1 ≤ #(PivotPool.W C lab (f (B.b t)))
    have hf : Future Q (B.b t) := fun f g e => by
      dsimp [Q]; rw [e t hbt, e (B.b t) le_rfl]
    have ins := insertion_law (u := u) rfl hx hab hb Q hf
    have heA : count (charged C lab B u x t) =
        count (fun τ => pre τ a = u ∧ x ∈ pre τ (B.b t) ∧ Q (pre τ)) :=
      count_congr _ _ (fun _ => Iff.rfl)
    have heB : count (fun τ => pre τ (a+1) = insert x u ∧ Q (pre τ)) =
        count (Wanted C lab 1 G B.b t) := count_congr _ _ (fun _ => Iff.rfl)
    rw [← heA, heB] at ins
    change count (charged C lab B u x t) / massU =
      ((B.b t-a : ℕ) : ℝ)/((Fintype.card α-a : ℕ) : ℝ) *
      (count (Wanted C lab 1 G B.b t)/massS) at ins
    have hz : (0:ℝ) < B.z t := by
      exact_mod_cast (B.scales (B.b t) hp t (mem_Icc.mpr ⟨by omega,hH⟩)).1
    have hs : ((B.b t-a : ℕ) : ℝ) ≤ 2*(B.z t:ℝ) := by exact_mod_cast scale t hts hab
    rw [div_eq_iff hU.ne'] at ins
    rw [ins]
    dsimp only [K]
    calc
      _ = ((B.b t-a : ℕ) : ℝ) * ((Fintype.card α : ℝ) / (B.z t : ℝ)^2 *
          count (Wanted C lab 1 G B.b t) * massU / (((Fintype.card α-a : ℕ) : ℝ)*massS)) := by ring
      _ ≤ (2*(B.z t:ℝ)) * _ := mul_le_mul_of_nonneg_right hs (by unfold count; positivity)
      _ = _ := by field_simp
  calc
    _ ≤ ∑ t ∈ (after B a).ts, K*((Fintype.card α : ℝ)/(B.z t : ℝ) * count (Wanted C lab 1 G B.b t)) :=
      sum_le_sum each
    _ ≤ K*(massS * priceBound B r F 1 0) := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ hK
      simp only [pow_one, Nat.add_zero] at second
      convert second using 1
      · apply sum_congr rfl
        intro t _
        congr 1
      · congr 1
    _ = _ := by
      change massU * (2/((Fintype.card α-a : ℕ) : ℝ)) / massS *
        (massS * priceBound B r F 1 0) = massU * (2/((Fintype.card α-a : ℕ) : ℝ)) * _
      field_simp

end AcquiredWitnessCharge
