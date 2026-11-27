import ClosureSystems.T1Closure.Basic
import ClosureSystems.G2Product
/-! # Sanity checks (not part of any proof)

These checks compare the definitions with small known values (N(2) = 14, M(3) = 61, L(3) = 8, a(3) = 4,
a(4) = 50; see OEIS A102897, A102896 and A235604) and evaluate
both sides of some finite identities used in the proof on small ground sets. They use `native_decide` and
`#eval`, so they trust the compiler; no theorem imports this file. They were moved here unchanged from
`T1Closure/Basic.lean` and `G2Product.lean`. Run them with `lake build ClosureSystems.Checks`. -/

open Finset

namespace Davis

/-! Sanity checks of the definitions against OEIS (these use `native_decide`, i.e. they are
computations, not part of any proof below). -/
example : N 2 = 14 := by native_decide
example : M 3 = 61 := by native_decide
example : L 3 = 8 := by native_decide

/-! ## Sanity checks of `a` against OEIS A235604 (computations via `native_decide`;
these test the definitions and are not used by the theorems above) -/
open Pointwise in
example : a 3 = 4 := by
  have h := sum_fixed_eq 3
  have h2 : (∑ σ : Equiv.Perm (Fin 3),
      ((T1Fam (Fin 3)).filter (fun F => σ • F = F)).card) = 24 := by
    native_decide
  rw [h2, show Nat.factorial 3 = 6 from rfl] at h
  omega

open Pointwise in
example : a 4 = 50 := by
  have h := sum_fixed_eq 4
  have h2 : (∑ σ : Equiv.Perm (Fin 4),
      ((T1Fam (Fin 4)).filter (fun F => σ • F = F)).card) = 1200 := by
    native_decide
  rw [h2, show Nat.factorial 4 = 24 from rfl] at h
  omega

/-! Sanity checks (computations with `native_decide`, not used above): |E| = 2, 50 and
#NonT1E = 37 for n = 3, 4 (brute force in scripts/implications.py gives X = 2, 50 and D(3) = 37). -/
example : (EFam (0 : Fin 3) 1).card = 2 := by native_decide
example : (EFam (0 : Fin 4) 1).card = 50 := by native_decide
example : (NonT1E (Fin 3)).card = 37 := by native_decide

end Davis

/-! Sanity checks: |G₂(n)| = 4, 14, 128 for n = 1, 2, 3 (log₂ = 2.00, 3.81, 7.00 in results/g2_count.md), and the two
sides of `N_mul_le_prod` for n = 1, 2, 3 (N = 4, 14, 122; for n = 2 the bound is attained). -/
section checks
open G2Product
#eval ((G2Trunc (Fin 1) 1).card, (G2Trunc (Fin 2) 2).card, (G2Trunc (Fin 3) 3).card)
#eval (List.range 4).map (fun n => ((Davis.ICFam (Fin n)).card * 2 ^ (2 ^ n - 1),
  2 * ∏ j ∈ range n, Zlev (Fin n) j))
-- Theorem R at k = 1 (n = 2, 3) and k = 2 (n = 4): (N, N^(k), left side, right side); compare
-- data/t1_reduction_check.log: N^(k) = 8, 90, 1090 and N = 14, 122, 4960.
#eval ((Davis.ICFam (Fin 2)).card, NK (Fin 2) 1,
  (Davis.ICFam (Fin 2)).card * 2 ^ (∑ i ∈ range 1, (2 : ℕ).choose i) * 2 ^ (2 : ℕ).choose 1,
  2 * (∏ i ∈ range 1, Zlev (Fin 2) i) * NK (Fin 2) 1)
#eval ((Davis.ICFam (Fin 3)).card, NK (Fin 3) 1,
  (Davis.ICFam (Fin 3)).card * 2 ^ (∑ i ∈ range 1, (3 : ℕ).choose i) * 2 ^ (3 : ℕ).choose 1,
  2 * (∏ i ∈ range 1, Zlev (Fin 3) i) * NK (Fin 3) 1)
#eval ((Davis.ICFam (Fin 4)).card, NK (Fin 4) 2,
  (Davis.ICFam (Fin 4)).card * 2 ^ (∑ i ∈ range 2, (4 : ℕ).choose i) * 2 ^ (4 : ℕ).choose 2,
  2 * (∏ i ∈ range 2, Zlev (Fin 4) i) * NK (Fin 4) 2)
-- Lemma 0: 2^{C(n,k)}·Ω(n) computed over upper-closed U; should equal N^(k) = 90 (n = 3, k = 1), 1090 (n = 4, k = 2).
#eval (∑ U ∈ upperFams (Fin 3) 1, 2 ^ ((3 : ℕ).choose 1 - (forced 1 U).card),
  ∑ U ∈ upperFams (Fin 4) 2, 2 ^ ((4 : ℕ).choose 2 - (forced 2 U).card))
-- Theorem G lower bound: 2^{K + Σ_{j>⌊n/2⌋} ⌈C(n,j)/n⌉} against |G₂(n)| for n = 3, 4 (32 ≤ 128, 256 ≤ 6370).
#eval (2 ^ ((3 : ℕ).choose 1 + ∑ j ∈ Ioc 1 3, ((3 : ℕ).choose j + 3 - 1) / 3), (G2Trunc (Fin 3) 3).card)
#eval (2 ^ ((4 : ℕ).choose 2 + ∑ j ∈ Ioc 2 4, ((4 : ℕ).choose j + 4 - 1) / 4), (G2Trunc (Fin 4) 4).card)
-- U1(i) for codes, against data/t1_reduction_check.log ("code-restricted N^(k) = 1090 <= U1 bound ... = 1090.0" at
-- n = 4, and bound 1419768.0 at n = 5): left side (computed with the decidable code predicate) and right side at n = 4,
-- and the right side at n = 5, which should be 1419768 · 2^10 = 1453842432.
#eval (omegaC (Fin 4) 2 (fun j C => isCode j C),
  Zlev (Fin 4) 2 * c2 (Fin 4) 2 (fun j C => isCode j C) *
    ∏ j ∈ Ico 5 5, Yc (Fin 4) (fun j C => isCode j C) j)
#eval Zlev (Fin 5) 2 * c2 (Fin 5) 2 (fun j C => isCode j C) * ∏ j ∈ Ico 5 6, Yc (Fin 5) (fun j C => isCode j C) j
-- Corollary U2 at n = 4, k = 2 (m = 1): the two sides of `u2_codes`.
#eval (((Davis.ICFam (Fin 4)).filter (fun F => classOK 2 (fun j C => isCode j C)
    (F.filter (fun B => 2 < B.card)))).card * 2 ^ (∑ i ∈ range 2, (4 : ℕ).choose i) * 2 ^ (4 : ℕ).choose 2 *
    2 ^ (∑ l ∈ Ico 3 3, (4 : ℕ).choose l),
  2 * (∏ i ∈ range 2, Zlev (Fin 4) i) * (Zlev (Fin 4) 2 * c2 (Fin 4) 2 (fun j C => isCode j C) *
    ∏ j ∈ Ico 5 5, Yc (Fin 4) (fun j C => isCode j C) j))
end checks
