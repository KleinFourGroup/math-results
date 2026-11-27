import ClosureSystems.GoodCoreBudget

/-! Express a true window at a lower site p by its j exposed elements
D ⊆ p. Its available codimension-two cores are p.erase y for y∈D.
The missing probability on that sample is exactly the core-subset
probability used in the aggregate bound. -/
open Finset CoreMissCount GoodCoreBudget
open scoped Classical
namespace FacetSampleCores
variable {α : Type*} [Fintype α] [DecidableEq α]

lemma erase_inj (p : Finset α) {x y : α} (hx : x∈p) (hy : y∈p) (eq : p.erase x=p.erase y) : x=y := by
  by_contra neq
  have z : x∈p.erase y := mem_erase.mpr ⟨neq,hx⟩
  rw [← eq] at z
  exact notMem_erase x p z

lemma erase_image (p : Finset α) {a : ℕ} (sz : #p=a+1) :
    p.image (fun y => p.erase y)=p.powersetCard a := by
  apply eq_of_subset_of_card_le
  · intro T hT
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hT
    exact mem_powersetCard.mpr ⟨erase_subset ..,by rw [card_erase_of_mem hy,sz]; omega⟩
  · rw [card_image_of_injOn (fun x hx y hy eq => erase_inj p hx hy eq)]
    simp [sz,Nat.choose_succ_self_right]

def missedWindows (p : Finset α) (G : Finset (Finset α)) (j : ℕ) :=
  (p.powersetCard j).filter (fun D => ∀ y ∈ D, p.erase y ∉ G)

lemma missed_eq (p : Finset α) {a : ℕ} (sz : #p=a+1) (G : Finset (Finset α)) (j : ℕ) :
    #(missedWindows p G j) = #(missed (p.powersetCard a) G j) := by
  let U := p.filter (fun y => p.erase y ∉ G)
  have e : missedWindows p G j=U.powersetCard j := by
    ext D; simp only [missedWindows,mem_filter,mem_powersetCard]; constructor
    · rintro ⟨⟨sub,card⟩,yes⟩; exact ⟨fun y hy => mem_filter.mpr ⟨sub hy,yes y hy⟩,card⟩
    · rintro ⟨sub,card⟩
      exact ⟨⟨fun _ h => (mem_filter.mp (sub h)).1,card⟩,fun _ h => (mem_filter.mp (sub h)).2⟩
  have mapped : U.image (fun y => p.erase y)=p.powersetCard a \ G := by
    rw [← erase_image p sz]; ext T
    simp only [U,mem_image,mem_filter,mem_sdiff]
    constructor
    · rintro ⟨y,⟨hy,ng⟩,rfl⟩; exact ⟨⟨_,hy,rfl⟩,ng⟩
    · rintro ⟨⟨y,hy,rfl⟩,ng⟩; exact ⟨y,⟨hy,ng⟩,rfl⟩
  have cards := congrArg Finset.card mapped
  rw [card_image_of_injOn (fun x hx y hy eq => erase_inj p (mem_filter.mp hx).1 (mem_filter.mp hy).1 eq)] at cards
  rw [e,missed,card_powersetCard,card_powersetCard,cards]

lemma lower_degree (P : Finset (Finset α)) (q : Finset α) {a : ℕ}
    (rp : ∀ p ∈ P, #p=a+1) (rq : #q=a+2) (N : Finset P) (sub : ∀ p ∈ N, p.val⊆q) :
    #N ≤ Fintype.card α := by
  have h : N.image Subtype.val ⊆ q.powersetCard (a+1) := by
    intro p hp; obtain ⟨s,hs,rfl⟩ := mem_image.mp hp
    exact mem_powersetCard.mpr ⟨sub s hs,rp s s.property⟩
  have c := card_le_card h
  rw [card_image_of_injective _ Subtype.val_injective,card_powersetCard,rq,Nat.choose_succ_self_right] at c
  exact c.trans (rq ▸ q.card_le_univ)

lemma upper_degree (Q : Finset (Finset α)) (p : Finset α) {a : ℕ}
    (rq : ∀ q ∈ Q, #q=a+2) (rp : #p=a+1) (N : Finset Q) (sub : ∀ q ∈ N, p⊆q.val) :
    #N ≤ Fintype.card α := by
  have h : N.image Subtype.val ⊆ univ.image (fun y : α => insert y p) := by
    intro q hq; obtain ⟨s,hs,rfl⟩ := mem_image.mp hq
    have len := rq s s.property
    have strict : p⊂s.val := Finset.ssubset_iff_subset_ne.mpr ⟨sub s hs,fun e => by rw [← e] at len; omega⟩
    obtain ⟨y,ym,sub'⟩ := ssubset_iff_exists_cons_subset.mp strict
    exact mem_image.mpr ⟨y,mem_univ _,eq_of_subset_of_card_le (by simpa using sub') (by rw [card_insert_of_notMem ym]; omega)⟩
  have c := (card_le_card h).trans (card_image_le.trans (card_univ (α := α)).le)
  rwa [card_image_of_injective _ Subtype.val_injective] at c

end FacetSampleCores
