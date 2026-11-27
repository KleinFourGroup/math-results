import Mathlib

/-! In a finite graph sample s vertices independently with replacement.
Predict a site's bit from the first sampled neighbor, using zero if none
occurs. A single fixed sample works for an arbitrary given law of masks. -/
open Finset
open scoped Classical
namespace FirstNeighborSample
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

noncomputable def avg (s : ℕ) (f : List V → ℝ) : ℝ :=
  match s with
  | 0 => f []
  | s+1 => (∑ a : V, avg s (fun xs => f (a::xs)))/(Fintype.card V:ℝ)

omit [DecidableEq V] in
lemma avg_const (s : ℕ) (x : ℝ) : avg s (fun _ : List V => x)=x := by
  induction s with
  | zero => rfl
  | succ s ih =>
    simp [avg,ih,ne_of_gt (Nat.cast_pos (α := ℝ).mpr (Fintype.card_pos (α := V)))]

omit [DecidableEq V] [Nonempty V] in
lemma avg_sum {I : Type*} (S : Finset I) (s : ℕ) (f : I → List V → ℝ) :
    avg s (fun xs => ∑ i ∈ S, f i xs) = ∑ i ∈ S, avg s (f i) := by
  induction s generalizing f with
  | zero => rfl
  | succ s ih =>
    simp only [avg]
    simp_rw [ih (fun i xs => f i (_::xs))]
    rw [sum_comm,sum_div]

omit [DecidableEq V] [Nonempty V] in
lemma avg_mul (s : ℕ) (w : ℝ) (f : List V → ℝ) :
    avg s (fun xs => w*f xs) = w*avg s f := by
  induction s generalizing f with
  | zero => rfl
  | succ s ih => simp only [avg,ih,← mul_sum,mul_div_assoc]

omit [DecidableEq V] in
lemma choose (s : ℕ) (f : List V → ℝ) : ∃ xs, xs.length=s ∧ f xs≤avg s f := by
  induction s generalizing f with
  | zero => exact ⟨[],rfl,le_rfl⟩
  | succ s ih =>
    let val := fun a : V => avg s (fun xs => f (a::xs))
    have pos : (0:ℝ)<(Fintype.card V:ℝ) := by exact_mod_cast Fintype.card_pos
    have optimal : ∃ a : V, val a ≤ (∑ a : V, val a)/(Fintype.card V:ℝ) := by
      by_contra! h
      have lt := sum_lt_sum_of_nonempty (s := (univ : Finset V)) univ_nonempty (fun a _ => h a)
      simp only [sum_const,card_univ,nsmul_eq_mul] at lt
      rw [show (Fintype.card V:ℝ)*((∑ a : V, val a)/(Fintype.card V:ℝ))=∑ a : V, val a by field_simp] at lt
      exact lt_irrefl _ lt
    obtain ⟨a,ha⟩ := optimal
    obtain ⟨xs,len,bd⟩ := ih (fun xs => f (a::xs))
    exact ⟨a::xs,by simp [len],bd.trans ha⟩

def predict (N : Finset V) (mask : V → Bool) : List V → Bool
  | [] => false
  | a::xs => if a ∈ N then mask a else predict N mask xs

noncomputable def error (N : Finset V) (mask : V → Bool) (v : V) (xs : List V) : ℝ :=
  if predict N mask xs = mask v then 0 else 1

def disagree (N : Finset V) (mask : V → Bool) (v : V) := N.filter (fun q => mask q ≠ mask v)

lemma step (N : Finset V) (mask : V → Bool) (v : V) (s : ℕ) :
    avg (s+1) (error N mask v) = (#(disagree N mask v):ℝ)/(Fintype.card V:ℝ) +
      ((Fintype.card V:ℝ)-#N)/(Fintype.card V:ℝ)*avg s (error N mask v) := by
  let D := disagree N mask v
  let M := (univ \ N)
  have term (a : V) : avg s (fun xs => error N mask v (a::xs)) =
      (if a ∈ D then 1 else 0) + (if a ∈ M then avg s (error N mask v) else 0) := by
    by_cases h : a ∈ N
    · by_cases same : mask a = mask v <;> simp [error,predict,h,same,D,M,disagree,avg_const]
    · simp only [error,predict,D,M,disagree,mem_filter,h,false_and,↓reduceIte,
        mem_sdiff,mem_univ,not_false_eq_true,and_self,zero_add]
      rfl
  have count' (S : Finset V) (z : ℝ) : (∑ a : V, if a ∈ S then z else 0)=(#S:ℝ)*z := by
    simp
  have msize : (#M:ℝ)=(Fintype.card V:ℝ)-#N := by
    unfold M
    rw [card_sdiff_of_subset (subset_univ N),card_univ,Nat.cast_sub (card_le_univ N)]
  rw [avg,sum_congr rfl (fun a _ => term a),sum_add_distrib,count',count',msize]
  unfold D; ring

theorem risk (N : Finset V) (mask : V → Bool) (v : V) (s : ℕ) (non : N.Nonempty) :
    avg s (error N mask v) ≤ (#(disagree N mask v):ℝ)/#N +
      (1-(#N:ℝ)/(Fintype.card V:ℝ))^s := by
  have n : (0:ℝ)<(Fintype.card V:ℝ) := by exact_mod_cast Fintype.card_pos
  have d : (0:ℝ)<(#N:ℝ) := by exact_mod_cast non.card_pos
  have le : (#N:ℝ)≤(Fintype.card V:ℝ) := by exact_mod_cast card_le_univ N
  have rem : 0≤((Fintype.card V:ℝ)-#N)/(Fintype.card V:ℝ) := div_nonneg (by linarith) n.le
  induction s with
  | zero =>
    have b : 0≤(#(disagree N mask v):ℝ)/#N := by positivity
    simp only [avg,error,pow_zero]; split <;> linarith
  | succ s ih =>
    rw [step,pow_succ]
    apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left ih rem)).trans_eq
    field_simp
    ring

theorem sample {I : Type*} [Fintype I] (G : Finset V) (neighbors : V → Finset V)
    (mask : I → V → Bool) (w : I → ℝ) (hw : ∀ i, 0≤w i) (s : ℕ) {g : ℕ}
    (hg : 0<g) (degree : ∀ v ∈ G, g≤#(neighbors v)) :
    ∃ xs : List V, xs.length=s ∧
      (∑ i, w i * ∑ v ∈ G, error (neighbors v) (mask i) v xs) ≤
      (∑ i, w i*(∑ v ∈ G, (#(disagree (neighbors v) (mask i) v):ℝ)))/(g:ℝ) +
      (∑ i, w i)*(#G:ℝ)*(1-(g:ℝ)/(Fintype.card V:ℝ))^s := by
  obtain ⟨xs,len,bd⟩ := choose s (fun xs => ∑ i, w i * ∑ v ∈ G, error (neighbors v) (mask i) v xs)
  refine ⟨xs,len,bd.trans ?_⟩
  rw [avg_sum]; simp_rw [avg_mul,avg_sum]
  have each (i : I) (v : V) (hv : v ∈ G) :
      avg s (error (neighbors v) (mask i) v) ≤ (#(disagree (neighbors v) (mask i) v):ℝ)/g +
        (1-(g:ℝ)/(Fintype.card V:ℝ))^s := by
    have deg : (g:ℝ)≤(#(neighbors v):ℝ) := by exact_mod_cast degree v hv
    have hi : (#(neighbors v):ℝ)≤(Fintype.card V:ℝ) := by exact_mod_cast card_le_univ _
    have n : (0:ℝ)<(Fintype.card V:ℝ) := by exact_mod_cast Fintype.card_pos
    have nn : (neighbors v).Nonempty := card_pos.mp (hg.trans_le (degree v hv))
    apply (risk _ _ _ _ nn).trans
    apply add_le_add (div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hg) deg)
    apply pow_le_pow_left₀ (sub_nonneg.mpr ((div_le_one n).mpr hi))
    exact sub_le_sub_left (div_le_div_of_nonneg_right deg n.le) _
  have max' := sum_le_sum (s := (univ : Finset I)) (fun i _ =>
    mul_le_mul_of_nonneg_left (sum_le_sum (s := G) (each i)) (hw i))
  apply max'.trans_eq
  simp only [sum_add_distrib,mul_add,sum_const,nsmul_eq_mul,← sum_div,
    ← mul_div_assoc,← sum_mul,mul_assoc]

end FirstNeighborSample
