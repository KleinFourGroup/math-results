import ClosureSystems.CleanupRequirements

/-! A short hit from u either acquires its assigned point, hits an
undiscarded actual violating site, or adds a discarded star centre within
the first three positions. Each centre is paid only once. -/
open Finset ChainModel StoppedDyadCharge AcquiredPointLift ChangingWitnesses
open CleanupRequirements BadPivotFuture
open scoped Classical
namespace ShortGapStars
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem source (C : Family α) (name : Finset α → α) (u marks : Finset α)
    (hx : name u ∉ u) {H : ℕ} (huH : #u<H) (hH : H≤Fintype.card α)
    (room : #u+3≤Fintype.card α) :
    count (fun τ => pre τ #u=u ∧ hit C #u H (pre τ)) ≤
      count (fun τ => pre τ #u=u) *
        (((H-#u:ℕ):ℝ)/((Fintype.card α-#u:ℕ):ℝ) +
        (#(centers name marks u):ℝ)*(3/((Fintype.card α-#u:ℕ):ℝ)) +
        ∑ q ∈ (plain C name marks u).filter (fun q => #q≤H),
          1/((Fintype.card α-#u).choose (#q-#u):ℝ)) := by
  let A := centers name marks u
  let E := (plain C name marks u).filter (fun q => #q≤H)
  let visit (τ : Ordering α) := pre τ #u=u
  let named (τ : Ordering α) := visit τ ∧ name u ∈ pre τ H
  let star (y : α) (τ : Ordering α) := visit τ ∧ y ∈ pre τ (#u+3)
  let edge (q : Finset α) (τ : Ordering α) := visit τ ∧ pre τ #q=q
  let extras (τ : Ordering α) := named τ ∨ ∃ y ∈ A, star y τ
  have cover := StoppedEndpointCover.count_le_sum E (fun τ => visit τ ∧ hit C #u H (pre τ)) extras edge (by
    intro τ h
    obtain ⟨vis,i,hi,live⟩ := h
    obtain ⟨low,high⟩ := mem_Ioc.mp hi
    have rk := card_pre τ (high.trans hH)
    have sub : u ⊆ pre τ i := vis ▸ PoolChain.pre_mono τ low.le
    by_cases present : name u ∈ pre τ i
    · exact Or.inl (Or.inl ⟨vis,PoolChain.pre_mono τ high present⟩)
    have viol : pre τ i ∈ violates C name u := mem_filter.mpr
      ⟨live,ssubset_of_subset_of_ne sub (by intro e; rw [← e] at rk; omega),present⟩
    by_cases marked : 2≤#(pre τ i\u) ∧ #(pre τ i\u)≤3 ∧ ((pre τ i\u)∩marks).Nonempty
    · obtain ⟨y,hy⟩ := marked.2.2
      obtain ⟨mem,hyM⟩ := mem_inter.mp hy
      have size := marked.2.1
      rw [card_sdiff_of_subset sub,rk] at size
      obtain ⟨hyi,hyu⟩ := mem_sdiff.mp mem
      exact Or.inl (Or.inr ⟨y,mem_filter.mpr ⟨hyM,hyu,fun e => present (e ▸ hyi)⟩,
        vis,PoolChain.pre_mono τ (by omega) hyi⟩)
    · exact Or.inr ⟨pre τ i,mem_filter.mpr ⟨mem_filter.mpr ⟨viol,marked⟩,by omega⟩,vis,by rw [rk]⟩)
  have exc := StoppedEndpointCover.count_le_sum A extras named star (fun _ h => h)
  have nEq : count named=((H-#u:ℕ):ℝ)/((Fintype.card α-#u:ℕ):ℝ)*count visit :=
    point_at_end rfl hx huH hH
  have sc (y : α) (hy : y ∈ A) : count (star y)=3/((Fintype.card α-#u:ℕ):ℝ)*count visit := by
    have h := point_at_end (v := u) rfl (mem_filter.mp hy).2.1 (H := #u+3) (by omega) room
    simpa only [Nat.add_sub_cancel_left,Nat.cast_ofNat] using h
  have ec (q : Finset α) (hq : q ∈ E) :
      count (edge q)=1/((Fintype.card α-#u).choose (#q-#u):ℝ)*count visit := by
    have sub := ((mem_filter.mp (mem_filter.mp (mem_filter.mp hq).1).1).2.1).le
    have den : (0:ℝ)<((Fintype.card α-#u).choose (#q-#u):ℝ) := by
      exact_mod_cast Nat.choose_pos (Nat.sub_le_sub_right (card_le_univ q) _)
    have eq := transition sub rfl rfl
    have eq' : count (edge q)*((Fintype.card α-#u).choose (#q-#u):ℝ)=count visit := by
      unfold count edge visit; exact_mod_cast eq
    rw [one_div_mul_eq_div,eq_div_iff den.ne']; exact eq'
  rw [nEq,sum_congr rfl sc,sum_const,nsmul_eq_mul] at exc
  rw [sum_congr rfl ec,← sum_mul] at cover
  apply (cover.trans (add_le_add exc le_rfl)).trans_eq
  dsimp only [A,E,visit]; ring

end ShortGapStars
