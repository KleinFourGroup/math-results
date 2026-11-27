import ClosureSystems.ForcedFibres

/-!
# Entropy of filling the forced sites of arbitrary admissible generators

Choose uniformly from a nonempty collection G of intersection-independent subfamilies
of a finite pool C. Adjoin fair bits on the sites strictly forced by the chosen generator.
The output probability is 1/(|G| 2^f) per possible output over a generator with f forced
sites. The theorems prove normalization and the exact Shannon entropy, including an empty
pool, using the actual irreducible map and the complete output support.
-/

open Finset BlockIndependent
namespace ForcedFibres

variable {α : Type*} [Fintype α] [DecidableEq α]

def outputs (C : Family α) (G : Finset (Family α)) : Finset (Family α) :=
  C.powerset.filter (fun T => irr T ∈ G)

noncomputable def filledMass (C : Family α) (G : Finset (Family α)) (T : Family α) : ℝ :=
  1 / ((#G : ℝ) * 2 ^ #(forcedSites C (irr T)))

/-- Integrating any function of the recovered generator gives its uniform average. -/
theorem pushforward (C : Family α) (G : Finset (Family α))
    (hG : ∀ A ∈ G, IntInd A ∧ A ⊆ C) (f : Family α → ℝ) :
    ∑ T ∈ outputs C G, filledMass C G T * f (irr T) = (∑ A ∈ G, f A) / #G := by
  classical
  have hmaps : ∀ T ∈ outputs C G, irr T ∈ G := fun _ h => (mem_filter.mp h).2
  rw [← sum_fiberwise_of_maps_to hmaps, sum_div]
  apply sum_congr rfl
  intro A ha
  have hf : (outputs C G).filter (fun T => irr T = A) =
      C.powerset.filter (fun T => irr T = A) := by
    ext T
    simp only [outputs, mem_filter]
    constructor
    · rintro ⟨⟨ht, _⟩, e⟩
      exact ⟨ht, e⟩
    · rintro ⟨ht, e⟩
      exact ⟨⟨ht, e ▸ ha⟩, e⟩
  rw [hf]
  calc
    _ = ∑ _T ∈ C.powerset.filter (fun T => irr T = A),
          1 / ((#G : ℝ) * 2 ^ #(forcedSites C A)) * f A := by
      apply sum_congr rfl
      intro T ht
      rw [filledMass, (mem_filter.mp ht).2]
    _ = f A / #G := by
      rw [sum_const, nsmul_eq_mul, card_fibre (hG A ha).1 (hG A ha).2]
      push_cast
      have hg : (0 : ℝ) < #G := by exact_mod_cast card_pos.mpr ⟨A, ha⟩
      field_simp

theorem total_mass (C : Family α) (G : Finset (Family α)) (hne : G.Nonempty)
    (hG : ∀ A ∈ G, IntInd A ∧ A ⊆ C) :
    ∑ T ∈ outputs C G, filledMass C G T = 1 := by
  have hg : (#G : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hne).ne'
  simpa [hg] using pushforward C G hG (fun _ => (1 : ℝ))

/-- The left side is the finite Shannon entropy in bits of the actual output law. -/
theorem filled_entropy (C : Family α) (G : Finset (Family α)) (hne : G.Nonempty)
    (hG : ∀ A ∈ G, IntInd A ∧ A ⊆ C) :
    -(∑ T ∈ outputs C G, filledMass C G T * Real.logb 2 (filledMass C G T)) =
      Real.logb 2 (#G : ℝ) + (∑ A ∈ G, (#(forcedSites C A) : ℝ)) / #G := by
  have hg : (#G : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hne).ne'
  have hlog (T : Family α) :
      -Real.logb 2 (filledMass C G T) = Real.logb 2 (#G : ℝ) + #(forcedSites C (irr T)) := by
    rw [filledMass, one_div, Real.logb_inv, neg_neg, Real.logb_mul hg (by positivity),
      Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  calc
    _ = ∑ T ∈ outputs C G, filledMass C G T *
          (Real.logb 2 (#G : ℝ) + #(forcedSites C (irr T))) := by
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro T _
      rw [← hlog T, mul_neg]
    _ = (∑ A ∈ G, (Real.logb 2 (#G : ℝ) + #(forcedSites C A))) / #G :=
      pushforward C G hG (fun A => Real.logb 2 (#G : ℝ) + #(forcedSites C A))
    _ = _ := by rw [sum_add_distrib, sum_const, nsmul_eq_mul, add_div]; field_simp

end ForcedFibres

