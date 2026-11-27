import Mathlib

/-! Allocate each saturated site to one eligible core when possible.
The assigned vertices embed in the lower row, including across distinct cores. -/
open Finset
open scoped Classical
namespace FirstGoodCore
variable {P Z : Type} [DecidableEq P] [Fintype P] [Fintype Z]
variable (C : Z → Finset P) (N : (z : Z) → C z → Finset (C z)) (g : ℕ) (S : Finset P)

def eligible (p : P) (z : Z) : Prop := ∃ h : p∈C z, g ≤ #(N z ⟨p,h⟩)
noncomputable def chosen (p : P) : Option Z :=
  if h : p∈S ∧ ∃ z, eligible C N g p z then some h.2.choose else none
noncomputable def assigned (z : Z) : Finset (C z) :=
  univ.filter (fun v => chosen C N g S v.val=some z)
noncomputable def advice : Finset P := S.filter (fun p => ¬∃ z, eligible C N g p z)

lemma chosen_ok (p : P) (z : Z) (h : chosen C N g S p=some z) : eligible C N g p z := by
  unfold chosen at h; split at h
  next yes =>
    have eq := Option.some.inj h
    exact eq ▸ yes.2.choose_spec
  next => contradiction

theorem degree (z : Z) (v : C z) (h : v∈assigned C N g S z) : g ≤ #(N z v) := by
  obtain ⟨_,d⟩ := chosen_ok C N g S v.val z (mem_filter.mp h).2
  exact d

theorem injective : Function.Injective (fun a : (z : Z) × assigned C N g S z => a.2.val.val) := by
  rintro ⟨z,v⟩ ⟨t,w⟩ eq
  have zv := (mem_filter.mp v.property).2
  have tw := (mem_filter.mp w.property).2
  change v.val.val=w.val.val at eq
  rw [eq,tw] at zv
  obtain rfl := Option.some.inj zv
  congr 1; exact Subtype.ext (Subtype.ext eq)

theorem cover (p : P) (hp : p∈S) :
    p∈advice C N g S ∨ ∃ z, ∃ v : assigned C N g S z, v.val.val=p := by
  by_cases ex : ∃ z, eligible C N g p z
  · right
    let z := ex.choose
    obtain ⟨h,_⟩ := ex.choose_spec
    have ch : chosen C N g S p=some z := by simp [chosen,hp,ex,z]
    exact ⟨z,⟨⟨p,h⟩,mem_filter.mpr ⟨mem_univ _,ch⟩⟩,rfl⟩
  · exact Or.inl (mem_filter.mpr ⟨hp,ex⟩)

end FirstGoodCore
