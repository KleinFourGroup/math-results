import ClosureSystems.EntropyObservations
import ClosureSystems.WindowEntropyBudget

/-! Encode a finite hub mask by light bits, directly advised saturated
bits, and a list of (possibly overlapping) mask observations on cores. -/
open Finset Real SplitEntropy FarStarEntropy EntropyFibers EntropyObservations
open scoped Classical
namespace MaskPieceEntropy
variable {A P Z : Type} [Fintype A] [Fintype P] [DecidableEq P] [Fintype Z]

private def value {L D Z : Type} (Y : Z → Type) : (L ⊕ D) ⊕ Z → Type
  | .inl _ => Bool
  | .inr z => Y z

private instance {L D Z : Type} (Y : Z → Type) [∀ z, Fintype (Y z)] :
    (i : (L ⊕ D) ⊕ Z) → Fintype (value Y i)
  | .inl _ => inferInstanceAs (Fintype Bool)
  | .inr z => inferInstanceAs (Fintype (Y z))

private noncomputable def distribution {X : Type} (f : A → X) (m : A → ℝ) (x : X) :=
  ∑ a, if f a=x then m a else 0

private lemma actual {X : Type} [DecidableEq X] (f : A → X) (m : A → ℝ) :
    atSymbol f m=distribution f m := by
  funext x; apply sum_congr rfl; intro a _
  by_cases h : f a=x <;> simp [h]

theorem pieces (mask : A → Finset P) (m : A → ℝ) (hm : ∀ a, 0 ≤ m a)
    (L D : Finset P) {Y : Z → Type} [∀ z, Fintype (Y z)]
    (read : (z : Z) → Finset P → Y z)
    (sep : ∀ a b, m a≠0 → m b≠0 →
      (∀ p ∈ L, (p∈mask a ↔ p∈mask b)) → (∀ p ∈ D, (p∈mask a ↔ p∈mask b)) →
      (∀ z, read z (mask a)=read z (mask b)) → mask a=mask b) (t : ℝ) :
    potential (atSymbol mask m) ≤
      mass m*((#L:ℝ)*exp (-t)+(#D:ℝ)*log 2) +
      t*(∑ a, m a*(#(L ∩ mask a):ℝ))+
      ∑ z, potential (atSymbol (fun a => read z (mask a)) m) := by
  let J := (L ⊕ D) ⊕ Z
  let obs : (j : J) → Finset P → value Y j
    | .inl (.inl p), H => decide (p.val∈H)
    | .inl (.inr p), H => decide (p.val∈H)
    | .inr z, H => read z H
  have h := observes obs (univ : Finset J).toList mask m hm (fun a b ha hb same => by
    apply sep a b ha hb
    · intro p hp; have eq := same (.inl (.inl ⟨p,hp⟩)) (by simp)
      by_cases pa : p∈mask a <;> by_cases pb : p∈mask b <;> simp_all [obs]
    · intro p hp; have eq := same (.inl (.inr ⟨p,hp⟩)) (by simp)
      by_cases pa : p∈mask a <;> by_cases pb : p∈mask b <;> simp_all [obs]
    · intro z; exact same (.inr z) (by simp))
  rw [WindowEntropyBudget.sum_list _ _ (Finset.nodup_toList _)] at h
  have listset : (univ : Finset J).toList.toFinset=univ := by ext; simp
  rw [listset] at h
  let bitAt := fun p a => decide (p∈mask a)
  change _ ≤ ∑ j : (L ⊕ D) ⊕ Z, _ at h
  simp only [Fintype.sum_sum_type] at h
  simp only [actual] at h ⊢
  change potential (distribution mask m) ≤
    (∑ p : L, potential (distribution (bitAt p.val) m))+
    (∑ p : D, potential (distribution (bitAt p.val) m))+
    ∑ z, potential (distribution (fun a => read z (mask a)) m) at h
  have light := sum_le_sum (s := (univ : Finset L)) (fun p _ => priced (bitAt p.val) m hm t)
  have direct := sum_le_sum (s := (univ : Finset D)) (fun p _ =>
    potential_le_log_card (symbol_nn (bitAt p.val) m hm))
  simp only [mass_symbol,Fintype.card_bool,Nat.cast_ofNat,sum_const,card_univ,nsmul_eq_mul,Fintype.card_coe] at direct
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Fintype.card_coe,← mul_sum] at light
  have pos : (∑ p : L, mass (part (bitAt p.val) true m))=∑ a, m a*(#(L∩mask a):ℝ) := by
    unfold mass; rw [sum_comm]; apply sum_congr rfl; intro a _
    simp only [part,bitAt,decide_eq_true_eq]
    rw [sum_coe_sort L (fun p => if p∈mask a then m a else 0),← sum_filter,filter_mem_eq_inter,
      sum_const,nsmul_eq_mul,mul_comm]
  rw [pos] at light
  simp only [actual] at direct light
  linarith only [h,light,direct]

end MaskPieceEntropy
