import ClosureSystems.FirstNeighborSample
import ClosureSystems.PredictiveMaskEntropy

/-! The entropy of every mask on good vertices of an arbitrary local graph.
A single sample serves all vertices and all masks, and the graph need not
be regular. The graph term is the weighted number of directed disagreements
at good vertices; in a symmetric graph every mixed edge occurs at most twice. -/
open Finset Real SplitEntropy FirstNeighborSample PredictiveMaskEntropy
open scoped Classical
namespace CoreMaskCode
variable {V I : Type*} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype I]

def decode (N : Finset V) : List V → List Bool → Bool
  | v::vs, b::bs => if v ∈ N then b else decode N vs bs
  | _,_ => false

omit [Fintype V] [Nonempty V] in
lemma decoded (N : Finset V) (mask : V → Bool) (xs : List V) :
    decode N xs (xs.map mask) = predict N mask xs := by
  induction xs with
  | nil => rfl
  | cons v vs ih => simp [decode,predict,ih]

theorem bound (G : Finset V) (neighbors : V → Finset V) (mask : I → V → Bool)
    (w : I → ℝ) (hw : ∀ i, 0≤w i) (s : ℕ) {g : ℕ} (hg : 0<g)
    (degree : ∀ v ∈ G, g≤#(neighbors v)) {p : ℝ} (hp : 0<p) (hp1 : p<1) :
    potential (law (fun i (v : G) => mask i v) w) ≤
      mass w*((s:ℝ)*log 2 - (#G:ℝ)*log (1-p)) +
      (-log p)*((∑ i, w i*(∑ v ∈ G, (#(disagree (neighbors v) (mask i) v):ℝ)))/(g:ℝ) +
      mass w*(#G:ℝ)*(1-(g:ℝ)/(Fintype.card V:ℝ))^s) := by
  obtain ⟨xs,len,bd⟩ := sample G neighbors mask w hw s hg degree
  let key := fun i (j : Fin xs.length) => mask i (xs.get j)
  let guess := fun (word : Fin xs.length → Bool) (v : G) => decode (neighbors v) xs (List.ofFn word)
  have pred (i : I) (v : G) : guess (key i) v=predict (neighbors v) (mask i) xs := by
    unfold guess key
    have eq : List.ofFn (fun j => mask i (xs.get j))=xs.map (mask i) := by
      change List.ofFn (mask i ∘ xs.get)=_
      rw [← List.map_ofFn,List.ofFn_get]
    rw [eq,decoded]
  have e (i : I) : mistakes (guess (key i)) (fun v : G => mask i v) =
      ∑ v ∈ G, error (neighbors v) (mask i) v xs := by
    unfold mistakes error
    rw [← sum_attach G]
    apply sum_congr rfl
    intro v _
    rw [pred]; simp only [eq_comm]
  have h := charge w hw key (fun i (v : G) => mask i v) guess hp hp1
  simp_rw [e] at h
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,len,Nat.cast_pow,
    Nat.cast_ofNat,log_pow,Fintype.card_coe] at h
  have neg : 0≤-log p := neg_nonneg.mpr (log_nonpos hp.le hp1.le)
  have fee := mul_le_mul_of_nonneg_left bd neg
  unfold mass at *
  rw [sub_eq_add_neg,← neg_mul] at h
  convert h.trans (add_le_add le_rfl fee) using 1; congr!

end CoreMaskCode
