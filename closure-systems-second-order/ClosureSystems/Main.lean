import ClosureSystems.ThetaLattices
/-!
# The number of closure systems: the second-order term

This file is the entry point of the certificate. It restates the main theorems with their full statements
and repeats the definitions they use, so that a reader can check *what* is proved without opening the
other 182 files. Every theorem here is proved by a one-line reference to the development, and the
`#print axioms` commands at the end report the axioms the proofs depend on.

Notation: `K = Nat.choose n (n / 2)` is the size of the middle layer of the cube `2^[n]`, and
`Real.logb 2` is the base-2 logarithm. Permutations act on families of sets pointwise,
`σ • F = {σ '' X : X ∈ F}`; Mathlib scopes this action in the `Pointwise` namespace, hence `open Pointwise`.
-/

open Finset Real Davis Filter Pointwise

namespace ClosureSystems

/-! ## The definitions, unfolded

Each `example` below holds by `rfl` / `Iff.rfl`, i.e. it is the definition itself. -/

section definitions
variable {α : Type*} [DecidableEq α] [Fintype α]

/-- A family of subsets is intersection-closed if it contains `X ∩ Y` whenever it contains `X` and `Y`.
The empty family counts; nothing else (`∅`, the full set, singletons) is required. -/
example (F : Finset (Finset α)) : InterClosed F ↔ ∀ X ∈ F, ∀ Y ∈ F, X ∩ Y ∈ F := Iff.rfl

/-- A Moore family (closure system) is an intersection-closed family containing the full set. -/
example : MooreFam α = univ.filter (fun F => InterClosed F ∧ (univ : Finset α) ∈ F) := rfl

/-- A T1 closure system also contains `∅` and every singleton. -/
example (F : Finset (Finset α)) :
    IsT1 F ↔ InterClosed F ∧ (univ : Finset α) ∈ F ∧ (∅ : Finset α) ∈ F ∧ ∀ i : α, ({i} : Finset α) ∈ F :=
  Iff.rfl

example : ICFam α = univ.filter InterClosed := rfl
example : T1Fam α = univ.filter IsT1 := rfl

end definitions

/-- `N n`: intersection-closed families of subsets of an `n`-set (OEIS A102897). -/
example (n : ℕ) : N n = (ICFam (Fin n)).card := rfl
/-- `M n`: Moore families (closure systems) on an `n`-set (OEIS A102896). -/
example (n : ℕ) : M n = (MooreFam (Fin n)).card := rfl
/-- `L n`: T1 closure systems on an `n`-set. -/
example (n : ℕ) : L n = (T1Fam (Fin n)).card := rfl
/-- `a n`: T1 closure systems up to permutations of the ground set, i.e. the number of orbits of the
symmetric group acting on them. These are the lattices of subsets counted by D. M. Davis (OEIS A235604). -/
example (n : ℕ) : a n = Nat.card (MulAction.orbitRel.Quotient (Equiv.Perm (Fin n)) (t1Sub (Fin n))) := rfl
example {α : Type*} [DecidableEq α] [Fintype α] (F : Finset (Finset α)) : F ∈ t1Sub α ↔ IsT1 F := Iff.rfl

/-- `a n` agrees with Davis's original definition: equivalence classes of the relations
`S ≤ T :⟺ ⋃_{i∈S} X i ⊆ ⋃_{i∈T} X i` on subsets of `Fin n`, over all proper families of sets `X`, up to
permutations of `Fin n` (see `davisRel`, `DavisLat` and `davisSetoid` in `T1Closure/ImplicationsA.lean`).
This holds for every `n`, including `n = 0, 1`. -/
theorem davis_count (n : ℕ) : davisCount n = a n := davisCount_eq_a n
example (n : ℕ) : davisCount n = Nat.card (Quotient (davisSetoid (Fin n))) := rfl

/-- The four counts are ordered: `a n ≤ L n ≤ M n ≤ N n`. -/
theorem counts_ordered (n : ℕ) : a n ≤ L n ∧ L n ≤ M n ∧ M n ≤ N n :=
  ⟨a_le_L n, L_le_M n, M_le_N n⟩

/-! ## The main theorems -/

/-- **Main theorem.** `log₂ N(n) = K + Θ(K/n)`: for some absolute `C > 0` and all large `n`,
`K + K/(n+2) ≤ log₂ N(n) ≤ K + C·K/n`. -/
theorem theta : ∃ (n₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ n ≥ n₀,
    let K : ℝ := n.choose (n/2)
    K + K/(n+2) ≤ logb 2 (N n : ℝ) ∧ logb 2 (N n : ℝ) ≤ K + C*K/n :=
  ThetaGlobal.theta

/-- The lower bound of the main theorem holds for every `n ≥ 2`. -/
theorem theta_lower (n : ℕ) (hn : 2 ≤ n) :
    let K : ℝ := n.choose (n/2)
    K + K/(n+2) ≤ logb 2 (N n : ℝ) :=
  ThetaLower.lower_log n hn

/-- The same two-sided bound, with lower constant `1/4`, holds for every number `X` between `a(n)` and
`N(n)`; in particular for `L(n)`, `M(n)` and `a(n)`. -/
theorem all_counts : ∃ (n₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ n ≥ n₀, ∀ X : ℕ,
    a n ≤ X → X ≤ N n →
    let K : ℝ := n.choose (n/2)
    K + K/(4*n) ≤ logb 2 (X : ℝ) ∧ logb 2 (X : ℝ) ≤ K + C*K/n :=
  ThetaLattices.all_counts

/-- Closure systems (Moore families): `log₂ M(n) = K + Θ(K/n)`. -/
theorem closure_systems : ∃ (n₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ n ≥ n₀,
    let K : ℝ := n.choose (n/2)
    K + K/(4*n) ≤ logb 2 (M n : ℝ) ∧ logb 2 (M n : ℝ) ≤ K + C*K/n := by
  obtain ⟨n₀, C, hC, h⟩ := ThetaLattices.all_counts
  exact ⟨n₀, C, hC, fun n hn => h n hn _ ((a_le_L n).trans (L_le_M n)) (M_le_N n)⟩

/-- Davis's lattices of subsets: `log₂ a(n) = K + Θ(K/n)`. -/
theorem lattices : ∃ (n₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ n ≥ n₀,
    let K : ℝ := n.choose (n/2)
    K + K/(4*n) ≤ logb 2 (a n : ℝ) ∧ logb 2 (a n : ℝ) ≤ K + C*K/n :=
  ThetaLattices.lattices

/-- The same, stated for Davis's original definition of the count. -/
theorem davis_lattices : ∃ (n₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ n ≥ n₀,
    let K : ℝ := n.choose (n/2)
    K + K/(4*n) ≤ logb 2 (davisCount n : ℝ) ∧ logb 2 (davisCount n : ℝ) ≤ K + C*K/n := by
  obtain ⟨n₀, C, hC, h⟩ := ThetaLattices.lattices
  exact ⟨n₀, C, hC, fun n hn => by rw [davisCount_eq_a]; exact h n hn⟩

/-- An explicit lower bound for Davis's count, valid for every `n ≥ 64`. -/
theorem lattices_lower (n : ℕ) (hn : 64 ≤ n) :
    let K : ℝ := n.choose (n/2)
    K + K/n - 3*K/(n:ℝ)^2 ≤ logb 2 (a n : ℝ) :=
  ThetaLattices.orbit_coefficient n hn

/-- The lower coefficient is asymptotically at least `1` for every count between `a(n)` and `N(n)`:
for each `ε > 0`, eventually `log₂ X ≥ K + (1 - ε)·K/n`. -/
theorem lower_coefficient (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ X : ℕ, a n ≤ X →
      let K : ℝ := n.choose (n/2)
      K + (1 - ε)*K/n ≤ logb 2 (X : ℝ) :=
  ThetaLattices.lower_liminf ε hε

end ClosureSystems

/-! ## Axioms

Each command should print exactly `[propext, Classical.choice, Quot.sound]`, the standard axioms of
Lean and Mathlib. -/
#print axioms ClosureSystems.davis_count
#print axioms ClosureSystems.counts_ordered
#print axioms ClosureSystems.theta
#print axioms ClosureSystems.theta_lower
#print axioms ClosureSystems.all_counts
#print axioms ClosureSystems.closure_systems
#print axioms ClosureSystems.lattices
#print axioms ClosureSystems.davis_lattices
#print axioms ClosureSystems.lattices_lower
#print axioms ClosureSystems.lower_coefficient
