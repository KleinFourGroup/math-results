import ClosureSystems.VarianceSourceSum
import ClosureSystems.PropVDyadic

/-! # The actual dyads for the stopped variance bound

At height t from the middle k the scale is the largest multiple of 8w
by a power of two no greater than t−k. The pivot is k+z(t)/2. All covered
endpoints are used, including the partial dyad ending at k+L.
-/
open Finset ChainModel StoppedDyadCharge ChangingWitnesses WitnessVarianceTail
open scoped Classical Nat
namespace PaperVarianceBand
variable {α : Type*} [Fintype α] [DecidableEq α]

def scale (k w t : ℕ) := PropVDyadic.zf k (8*w) t
def pivot (k w t : ℕ) := k + scale k w t / 2

lemma z_bounds {k w L t : ℕ} (hw : 4 ≤ w) (hL : 8*w ≤ L) (ht : t ≤ k+L) :
    8*w ≤ scale k w t ∧ scale k w t ≤ L ∧ t-k ≤ 2*scale k w t := by
  have hz := PropVDyadic.zf_ok (lo := k) (by omega : 1 ≤ w) t
  have hmin : 8*w ≤ scale k w t := by
    unfold scale PropVDyadic.zf
    simpa using Nat.mul_le_mul_right (8*w) (Nat.one_le_two_pow (n := PropVDyadic.kOf k (8*w) t))
  refine ⟨hmin, ?_, hz.2⟩
  by_cases h : 8*w ≤ t-k
  · exact (PropVDyadic.kOf_spec (by omega : 0 < 8*w) h).1.trans (by omega)
  · simp only [scale, PropVDyadic.zf, PropVDyadic.kOf_small (by omega : t-k < 8*w), pow_zero, one_mul]
    exact hL

omit [DecidableEq α] in
def band (k w L q : ℕ) (hw : 4 ≤ w) (hL : 8*w ≤ L) (hq : 0 < q)
    (hground : k+L+16 ≤ Fintype.card α) (hden : k+L+4+q ≤ Fintype.card α)
    (hhalf : k+2*L ≤ Fintype.card α) : Band α :=
  let ts := Icc (k+8*w) (k+L)
  let b := pivot k w
  let pivots := ts.image b
  have hp (a : ℕ) (ha : a ∈ pivots) : k ≤ a ∧ a ≤ k+L := by
    obtain ⟨t,ht,rfl⟩ := mem_image.mp ha
    obtain ⟨_,hb,_⟩ := z_bounds hw hL (mem_Icc.mp ht).2
    dsimp [b,pivot]; omega
  { pivots := pivots, ts := ts, b := b, z := scale k w, H := k+L, L := L, q := q,
    qpos := hq, room := hground,
    denom := fun a ha => by have := hp a ha; omega,
    half := fun a ha => by have := hp a ha; omega,
    times := fun t ht => by
      obtain ⟨hlo,hhi⟩ := mem_Icc.mp ht
      have h := (PropVDyadic.kOf_spec (lo := k) (t := t) (by omega : 0<8*w) (by omega)).1
      change scale k w t ≤ t-k at h
      have hm := (z_bounds hw hL hhi).1
      exact ⟨hhi, mem_image_of_mem _ ht, by dsimp [b,pivot]; omega⟩,
    scales := fun a ha t ht => by
      obtain ⟨hmin,hmax,hscale⟩ := z_bounds hw hL (mem_Icc.mp ht).2
      have := hp a ha
      exact ⟨by omega,by omega,hmax⟩ }

end PaperVarianceBand
