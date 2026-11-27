import ClosureSystems.CoreMaskScale
import ClosureSystems.EntropyObservations

/-! The good-core price on an actual subset of the lower sites of a window.
An empty group costs zero even when the entire carrier is empty. -/
open Finset Real CoreMaskScale PredictiveMaskEntropy FirstNeighborSample SplitEntropy FarStarEntropy
open scoped Classical
namespace CoreGroupEntropy
variable {P A : Type} [DecidableEq P] [Fintype A]

noncomputable def groupRead (C : Finset P) (G : Finset C) (H : Finset P) (p : G) : Bool :=
  decide (p.val.val∈H)
noncomputable def count (C : Finset P) (G : Finset C) (N : C → Finset C) (H : Finset P) : ℝ :=
  ∑ v ∈ G, (#(disagree (N v) (fun b => decide (b.val∈H)) v):ℝ)

theorem fee (C : Finset P) (G : Finset C) (N : C → Finset C) (mask : A → Finset P)
    (m : A → ℝ) (hm : ∀ a, 0 ≤ m a) {n j g : ℕ} (hn : 2 ≤ n) (hc : #C ≤ n) (hg : 0 < g)
    (deg : ∀ v ∈ G, g ≤ #(N v)) (scale : 4*(n:ℝ)*log n ≤ (j:ℝ)*g) :
    potential (atSymbol (fun a => groupRead C G (mask a)) m) ≤
    mass m*((j:ℝ)*log 2+4/n)+(2*log n)/(g:ℝ)*(∑ a, m a*count C G N (mask a)) := by
  by_cases ex : G.Nonempty
  · obtain ⟨p,hp⟩ := ex
    letI : Nonempty C := ⟨p⟩
    have gc := (deg p hp).trans (N p).card_le_univ
    have c := CoreMaskScale.charge G N (fun a (v : C) => decide (v.val∈mask a))
      m hm hn (by simpa using hc) hg gc deg scale
    have eq : atSymbol (fun a => groupRead C G (mask a)) m =
        law (fun a (v : G) => decide (v.val.val∈mask a)) m := by
      funext b; apply sum_congr rfl; intro a _
      have e : groupRead C G (mask a)=(fun v : G => decide (v.val.val∈mask a)) := rfl
      by_cases h : groupRead C G (mask a)=b
      · have h' := e.symm.trans h
        simp only [h,h',ite_true]
      · have h' : (fun v : G => decide (v.val.val∈mask a))≠b := fun k => h (e.trans k)
        simp only [h,h',ite_false]
    rw [eq]; exact c
  · have zero : G=∅ := not_nonempty_iff_eq_empty.mp ex
    have subs : Subsingleton G := ⟨fun x _ => False.elim (ex ⟨x,x.property⟩)⟩
    letI : IsEmpty G := ⟨fun x => ex ⟨x,x.property⟩⟩
    let f := fun a => groupRead C G (mask a)
    have nn (b) : 0 ≤ atSymbol f m b := sum_nonneg (fun a _ => by split <;> simp_all)
    have b := potential_le_log_card nn
    have card : Fintype.card (G → Bool)=1 := by simp
    rw [card,Nat.cast_one,log_one,mul_zero] at b
    have emptyCount (H : Finset P) : count C G N H=0 := by simp [count,zero]
    simp only [emptyCount,mul_zero,sum_const_zero,add_zero]
    exact b.trans (mul_nonneg (mass_nonneg hm) (by positivity))

end CoreGroupEntropy
