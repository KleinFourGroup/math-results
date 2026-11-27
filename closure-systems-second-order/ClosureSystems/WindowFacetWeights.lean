import ClosureSystems.FacetSampleTail

/-! In a core window of an upper site q, the exposed faces are its
deletions q\{a} for the s selected elements a of q. The weighted
entropy multiplier is below one half in exponentially few such windows. -/
open Finset Real FacetSampleTail
open scoped Classical
namespace WindowFacetWeights
variable {V : Type*} [DecidableEq V]

noncomputable def value (S : Finset V) (s : ℕ) (w : V → ℝ) (b : ℝ) (T : Finset V) :=
  b-(∑ v ∈ S,w v)+(#S:ℝ)/s*(∑ v ∈ T, w v)

theorem atypical (S : Finset V) (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    {B b : ℝ} (hB : 1 ≤ B) (hb : 3/4 ≤ b)
    (cap : ∀ v, (#S:ℝ)*w v ≤ B) (inc : ∑ v ∈ S, w v ≤ 1)
    {s : ℕ} (sp : 0 < s) (hp : 0 < #S) (small : 2*s^2 ≤ #S) :
    (#((S.powersetCard s).filter (fun T => value S s w b T < 1/2)):ℝ) ≤
      2*((#S).choose s:ℝ)*exp (-(s:ℝ)/(64*B^2)) := by
  let x := fun v => ((#S:ℝ)/B)*w v
  let μ := (∑ v ∈ S, w v)/B
  let δ : ℝ := 1/(4*B)
  have Bp : 0 < B := by linarith
  have sr : (0:ℝ)<s := by exact_mod_cast sp
  have xm (v : V) : x v ≤ 1 := by dsimp [x]; rw [div_mul_eq_mul_div,div_le_one Bp]; exact cap v
  have mean : ∑ v ∈ S, x v=(#S:ℝ)*μ := by dsimp [x,μ]; rw [← mul_sum]; ring
  have m1 : μ≤1 := (div_le_one Bp).mpr (inc.trans hB)
  have tail := below S x (fun v => mul_nonneg (by positivity) (hw v)) xm hp small mean m1 (show 0 ≤ δ by dsimp [δ]; positivity)
  have incl : (S.powersetCard s).filter (fun T => value S s w b T < 1/2) ⊆
      (S.powersetCard s).filter (fun T => ∑ v ∈ T, x v ≤ (s:ℝ)*(μ-δ)) := by
    intro T hT; obtain ⟨mem,low⟩ := mem_filter.mp hT; refine mem_filter.mpr ⟨mem,?_⟩
    unfold value at low
    have q : (#S:ℝ)/s*(∑ v ∈ T, w v) ≤ (∑ v ∈ S,w v)-1/4 := by linarith
    rw [div_mul_eq_mul_div,div_le_iff₀ sr] at q
    dsimp [x,μ,δ]; rw [← mul_sum,div_mul_eq_mul_div,div_le_iff₀ Bp]
    convert q using 1; field_simp
  have exponent : -(s:ℝ)*δ^2/4 = -(s:ℝ)/(64*B^2) := by dsimp [δ]; field_simp; ring
  rw [exponent] at tail
  exact (Nat.cast_le.mpr (card_le_card incl)).trans tail

end WindowFacetWeights
