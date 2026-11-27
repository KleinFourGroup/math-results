import ClosureSystems.GlobalWindowAdvice
import ClosureSystems.AtWindowGlobal
import ClosureSystems.Finner
/-! On consecutive complete levels every facet has full outflow,
every column has the same weight in every window, and deleting any
exposed coordinate gives a good core with n-i other extensions. -/
open Finset Real RestrictedWindowOrder WindowCoverWeights WindowHubTransfer WindowSupportBounds
open CoreFlowMoment FacetPartnerCores GoodCoreBudget FacetSampleCores AtWindowGlobal
open scoped Classical
namespace FullLowerGeometry
variable {α : Type} [Fintype α] [DecidableEq α]
def rank (α : Type) [Fintype α] [DecidableEq α] (i : ℕ) := (univ : Finset α).powersetCard i
lemma rank_sz {i : ℕ} {p : Finset α} (hp : p∈rank α i) : #p=i := (mem_powersetCard.mp hp).2
lemma rank_mem {i : ℕ} {p : Finset α} (h : #p=i) : p∈rank α i := mem_powersetCard.mpr ⟨subset_univ _,h⟩
noncomputable def w (i : ℕ) (p : rank α i) (q : rank α (i+1)) : ℝ :=
  if p.val⊆q.val then 1/((Fintype.card α-i:ℕ):ℝ) else 0
lemma positive {i : ℕ} (h : i<Fintype.card α) (p : rank α i) (q : rank α (i+1)) :
    0<w i p q ↔ p.val⊆q.val := by
  unfold w; split <;> simp_all [show 0<Fintype.card α-i by omega]
lemma out {i : ℕ} (h : i<Fintype.card α) (p : rank α i) : outgoing (w i) p=1 := by
  unfold outgoing w
  rw [sum_coe_sort (rank α (i+1)) (fun q => if p.val⊆q then (1:ℝ)/((Fintype.card α-i:ℕ):ℝ) else 0),
    ←sum_filter,sum_const,nsmul_eq_mul]
  change (#(((univ : Finset α).powersetCard (i+1)).filter (fun q => p.val⊆q)):ℝ)*_=1
  rw [Finner.card_star (j:=i) (rank_sz p.property)]
  have hn : (0:ℝ)<(Fintype.card α-i:ℕ) := by exact_mod_cast (show 0<Fintype.card α-i by omega)
  field_simp
lemma inc {i : ℕ} (q : rank α (i+1)) :
    incoming (w i) q=((i+1:ℕ):ℝ)/((Fintype.card α-i:ℕ):ℝ) := by
  unfold incoming w
  rw [sum_coe_sort (rank α i) (fun p => if p⊆q.val then (1:ℝ)/((Fintype.card α-i:ℕ):ℝ) else 0),
    ←sum_filter,sum_const,nsmul_eq_mul]
  have eq : (rank α i).filter (fun p => p⊆q.val)=q.val.powersetCard i := by ext p; simp [rank,mem_powersetCard,and_comm]
  rw [eq,card_powersetCard,rank_sz q.property,Nat.choose_succ_self_right]; ring

lemma core {a : ℕ} (p : rank α (a+1)) (y : α) (hy : y∈p.val) {u : ℝ}
    (low : u≤1/((Fintype.card α-(a+1):ℕ):ℝ)) :
    Fintype.card α-(a+1) ≤ #(atCore (rank α (a+1)) (rank α (a+1+1)) (w (a+1)) u p (p.val.erase y)) := by
  let sub := p.valᶜ
  have sz := rank_sz p.property
  have domain : #sub=Fintype.card α-(a+1) := by rw [show #sub=Fintype.card α-#p.val from card_compl p.val,sz]
  rw [←domain]
  apply card_le_card_of_injOn (fun x => if h : x∈sub then
    (⟨insert x (p.val.erase y),rank_mem (by
      have hx : x∉p.val := mem_compl.mp h
      rw [card_insert_of_notMem (fun hh => hx (mem_of_mem_erase hh)),card_erase_of_mem hy,sz]; omega)⟩ : rank α (a+1)) else p)
  · intro x hx; change x∈sub at hx; simp only [dif_pos hx]
    have xp : x∉p.val := mem_compl.mp hx
    let q : rank α (a+1+1) := ⟨insert x p.val,rank_mem (by rw [card_insert_of_notMem xp,sz])⟩
    apply mem_filter.mpr; refine ⟨mem_biUnion.mpr ⟨q,mem_univ _,?_⟩,?_⟩
    · apply mem_filter.mpr; refine ⟨mem_univ _,?_,?_,?_⟩
      · intro eq; have e := congrArg Subtype.val eq
        change insert x (p.val.erase y)=p.val at e
        exact xp (by rw [←e]; exact mem_insert_self ..)
      · simpa [w,q,subset_insert] using low
      · have s : insert x (p.val.erase y)⊆insert x p.val := insert_subset_insert _ (erase_subset ..)
        simpa [w,q,s] using low
    · change p.val∩insert x (p.val.erase y)=p.val.erase y
      ext v; by_cases e : v=x <;> simp [e,xp,mem_erase] <;> tauto
  · intro x hx b hb eq; change x∈sub at hx; change b∈sub at hb; simp only [dif_pos hx,dif_pos hb] at eq
    have e := congrArg Subtype.val eq
    change insert x (p.val.erase y)=insert b (p.val.erase y) at e
    have h : x∈insert b (p.val.erase y) := by rw [←e]; exact mem_insert_self ..
    exact (mem_insert.mp h).resolve_right (fun h => (mem_compl.mp hx) (mem_of_mem_erase h))

lemma advice_empty {a g l j : ℕ} (U : Finset α) (S : Finset (rank α (a+1))) {ρ u : ℝ}
    (rankU : #U=l) (ex : l+j=a+1) (jp : 0<j) (pos : 0≤ρ) (hu : 0<u)
    (low : u≤1/((Fintype.card α-(a+1):ℕ):ℝ)) (gg : g≤Fintype.card α-(a+1)) (big : a+1<Fintype.card α) :
    GlobalWindowAdvice.advice (rank α (a+1)) (rank α (a+1+1)) (w (a+1)) U a g ρ u S=∅ := by
  apply eq_empty_iff_forall_notMem.mpr; intro p hp
  have h := (GlobalWindowAdvice.inside _ _ _ U S pos hu (fun p q h => (positive big p q).mp h)
    (fun p hp => rank_sz hp) rankU ex p hp).2
  obtain ⟨sz,none⟩ := mem_filter.mp h
  have len := (mem_powersetCard.mp sz).2
  obtain ⟨y,hy⟩ := card_pos.mp (len ▸ jp : 0<#(p.val\U))
  have yp := (mem_sdiff.mp hy).1
  apply none y hy
  apply mem_filter.mpr; refine ⟨mem_powersetCard.mpr ⟨erase_subset ..,?_⟩,gg.trans (core _ y yp low)⟩
  rw [card_erase_of_mem yp,rank_sz (mem_filter.mp p.property).1]; omega

end FullLowerGeometry
