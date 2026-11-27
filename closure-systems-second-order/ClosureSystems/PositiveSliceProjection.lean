import ClosureSystems.ShearerDeficit
import ClosureSystems.G2Product
/-! Positive-coordinate projection for the actual completed families:
all variable sites have at least r distinct coordinates. Shearer applied
to exactly r of them gives r log NK(n,r) ≤ n log NK(n-1,r-1). -/
open Finset Real Davis G2Product
open scoped Classical
namespace PositiveSliceProjection
variable {α : Type} [Fintype α] [DecidableEq α]
abbrev Rest (x : α) := {y : α // y≠x}
def families (α : Type) [Fintype α] [DecidableEq α] (r : ℕ) :=
  (ICFam α).filter (fun A => ∀ p : Finset α,#p<r → p∈A)
lemma full_mem (r : ℕ) : (univ : Finset (Finset α))∈families α r := by
  simp [families,ICFam,InterClosed]
lemma rest_card (x : α) : Fintype.card (Rest x)=Fintype.card α-1 := by
  rw [Fintype.card_subtype]
  have eq : (univ.filter (fun y : α => y≠x))=univ.erase x := by ext v; simp
  rw [eq,card_erase_of_mem (mem_univ x),card_univ]
def lift (x : α) (p : Finset (Rest x)) := insert x (p.map (Function.Embedding.subtype _))
lemma in_map (x : α) (p : Finset (Rest x)) : x∉p.map (Function.Embedding.subtype _) := by
  rintro h; obtain ⟨i,_,eq⟩ := mem_map.mp h; exact i.property eq
lemma lift_card (x : α) (p : Finset (Rest x)) : #(lift x p)=#p+1 := by
  rw [lift,card_insert_of_notMem (in_map x p),card_map]
lemma inter_lift (x : α) (p q : Finset (Rest x)) : lift x (p∩q)=lift x p∩lift x q := by
  unfold lift; rw [map_inter]; ext y; simp
lemma recover (x : α) (p : Finset α) (h : x∈p) : lift x (p.subtype (·≠x))=p := by
  unfold lift; rw [subtype_map]; ext y; by_cases eq : y=x <;> simp [eq,h]
def slice (x : α) (A : Finset (Finset α)) := univ.filter (fun p => lift x p ∈ A)
lemma slice_mem (x : α) {r : ℕ} {A : Finset (Finset α)} (hA : A∈families α r) :
    slice x A∈families (Rest x) (r-1) := by
  obtain ⟨hc,low⟩ := mem_filter.mp hA
  have closed : InterClosed A := (mem_filter.mp hc).2
  apply mem_filter.mpr; refine ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
  · intro p hp q hq; apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
    rw [inter_lift]; exact closed _ (mem_filter.mp hp).2 _ (mem_filter.mp hq).2
  · intro p hp; apply mem_filter.mpr; refine ⟨mem_univ _,low _ ?_⟩
    rw [lift_card]; omega

theorem step {r : ℕ} (rp : 0<r) {M : ℝ}
    (next : ∀ x : α,logb 2 (NK (Rest x) (r-1):ℝ)≤M) :
    (r:ℝ)*logb 2 (NK α r:ℝ) ≤ (Fintype.card α:ℝ)*M := by
  classical
  let G := (univ : Finset (Finset α)).filter (fun p => r≤#p)
  let F := families α r
  let T := F.image (·∩G)
  let pick := fun p : Finset α => if h : r≤#p then (exists_subset_card_eq h).choose else ∅
  have picked (p) (hp : p∈G) : pick p⊆p ∧ #(pick p)=r := by
    have h := (mem_filter.mp hp).2; simpa [pick,h] using (exists_subset_card_eq h).choose_spec
  let S := fun x : α => G.filter (fun p => x∈pick p)
  have deg (p) (hp : p∈G) : SoftEdge.deg univ S p=r := by
    unfold SoftEdge.deg
    have eq : univ.filter (fun x : α => p∈S x)=pick p := by ext x; simp [S,hp]
    rw [eq,(picked p hp).2]
  have tc : #T=NK α r := by
    change #(F.image (·∩G))=#F
    apply card_image_of_injOn
    intro A hA B hB eq; change A∩G=B∩G at eq; ext p
    by_cases hi : r≤#p
    · have hG : p∈G := mem_filter.mpr ⟨mem_univ _,hi⟩
      simpa [hG] using (show p∈A∩G ↔ p∈B∩G by rw [eq])
    · exact iff_of_true ((mem_filter.mp hA).2 _ (by omega)) ((mem_filter.mp hB).2 _ (by omega))
  have ne : T.Nonempty := ⟨univ∩G,mem_image.mpr ⟨univ,full_mem _,rfl⟩⟩
  have sh := ShearerDeficit.shearer_deficit G T (fun D hD => by
    obtain ⟨a,_,rfl⟩ := mem_image.mp hD; exact inter_subset_right) ne univ S
    (fun _ _ => filter_subset _ _) r rp (fun p hp => (deg p hp).le)
  have zero : (∑ p∈G,(1-(SoftEdge.deg univ S p:ℝ)/r))=0 := sum_eq_zero (fun p hp => by rw [deg p hp]; simp [rp.ne'])
  rw [zero,add_zero,tc] at sh
  have one (x : α) : logb 2 (#(T.image (·∩S x)):ℝ) ≤ M := by
    let D := families (Rest x) (r-1)
    let dec := fun H : Finset (Finset (Rest x)) => H.image (lift x)∩S x
    have inc : T.image (·∩S x) ⊆ D.image dec := by
      intro Y hY; obtain ⟨U,hU,rfl⟩ := mem_image.mp hY
      obtain ⟨A,hA,rfl⟩ := mem_image.mp hU
      apply mem_image.mpr; refine ⟨slice x A,slice_mem x hA,?_⟩
      ext p; by_cases hp : p∈S x
      · have pg := (mem_filter.mp hp).1
        have xp := (picked p pg).1 (mem_filter.mp hp).2
        simp only [dec,mem_inter,hp,pg,and_true]
        constructor
        · intro h; obtain ⟨b,hb,rfl⟩ := mem_image.mp h; exact (mem_filter.mp hb).2
        · intro h; refine mem_image.mpr ⟨p.subtype (·≠x),?_,recover x p xp⟩
          apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩; rw [recover x p xp]; exact h
      · simp [dec,hp]
    have card : #(T.image (·∩S x))≤NK (Rest x) (r-1) := (card_le_card inc).trans card_image_le
    apply (logb_le_logb_of_le (by norm_num : (1:ℝ)<2) _ (Nat.cast_le.mpr card)).trans (next x)
    exact_mod_cast (ne.image _).card_pos
  have all := sum_le_sum (s:=univ) (fun x _ => one x)
  simp only [sum_const,card_univ,nsmul_eq_mul] at all
  have rr : (0:ℝ)<r := by exact_mod_cast rp
  rw [←div_eq_inv_mul,le_div_iff₀ rr,mul_comm] at sh
  exact sh.trans all
end PositiveSliceProjection
