module
public import Incidence.PairRates

@[expose] public section
open Selection Finset Filter Topology Real Sockets
open scoped Classical
noncomputable section
namespace Codes.Simple.ParallelPairs

variable {Y : Type} {n k d m j : ℕ} {tag : Fin k → Y}
  {v : Fin k → Fin d} {w : Fin k → Fin m}


def free (A : Finset (Occ n w)) (x : Wire n k) : Prop :=
  ∀ p ∈ A, first p ≠ x ∧ second p ≠ x

theorem unused_port {A : Finset (Occ n w)} {p : Occ n w} (ha : regular A) (hn : p ∉ A) :
    free A (first p) ∨ free A (second p) := by
  by_contra ht
  simp only [free,ne_eq] at ht
  push Not at ht
  obtain ⟨⟨q,hq,h1⟩,r,hr,h2⟩ := ht
  have he : q.1 = p.1 := by
    by_cases h : first q = first p
    · exact congrArg (fun z : Wire n k => z.1) h
    · exact congrArg (fun z : Wire n k => z.1) (h1 h)
  have he' : r.1 = p.1 := by
    by_cases h : first r = second p
    · exact congrArg (fun z : Wire n k => z.1) h
    · exact congrArg (fun z : Wire n k => z.1) (h2 h)
  obtain rfl : q = r := ha hq hr (he.trans he'.symm)
  have hi := q.2.property.1
  have hj := p.2.property.1
  apply hn
  have hp : q = p := by
    apply Prod.ext he
    apply Subtype.ext
    replace h1 := or_iff_not_imp_left.mpr h1
    replace h2 := or_iff_not_imp_left.mpr h2
    apply Prod.ext <;>
      simp only [first,second,Prod.mk.injEq,he,true_and] at h1 h2 ⊢ <;> omega
  exact hp ▸ hq

variable (tag v) (A : Finset (Occ n w))

theorem second_chance {x y : Wire n k} (h : free A x) (hxy : x ≠ y) (hy : y.1 ∈ seen A) :
    ((unused A).card:ℝ) * averageHit tag v A x y ≤ weight tag v A * k := by
  let f (z : Fin n) : Wire n k := (z,x.2)
  have he (z) (hz : z ∈ unused A) : averageHit tag v A (f z) y = averageHit tag v A x y := by
    let g : Design n tag := trade (x:=x) (y:=f z) rfl
    have hg : ∀ p ∈ A, g.val (first p) = first p ∧ g.val (second p) = second p := by
      intro p hp
      refine ⟨trade_off _ (h p hp).1 ?_,trade_off _ (h p hp).2 ?_⟩
      · intro hx
        have h0 := (unused_off hp).1
        rw [hx] at h0
        exact h0 hz
      intro hx
      have h0 := (unused_off hp).2
      rw [hx] at h0
      exact h0 hz
    have hgx : g.val x = f z := trade_first _
    have hgy : g.val y = y := trade_off _ hxy.symm (fun hh =>
      (mem_sdiff.mp hz).2 ((show y.1 = z from congrArg Prod.fst hh) ▸ hy))
    rw [← hit_invariant (x:=x) (y:=y) tag v A g hg,hgx,hgy]
  rw [← nsmul_eq_mul,← sum_const]
  have hsum : ∑ z ∈ unused A, averageHit tag v A (f z) y =
      ∑ _z ∈ unused A, averageHit tag v A x y := sum_congr rfl he
  rw [← hsum,hit_all tag v A (unused A) f (fun _ => y),weight,← Selection.Dist.right]
  apply Selection.Dist.mono
  intro e
  split_ifs
  · rw [one_mul]
    apply Nat.cast_le.mpr
    apply le_trans _ (show (univ : Finset (Fin k)).card ≤ k by simp)
    apply card_le_card_of_injOn (fun z => (e.val (f z)).2)
    · exact fun _ _ => mem_univ _
    intro a ha b hb hz
    have h1 := (Prod.mk.inj (mem_filter.mp ha).2).1
    have h2 := (Prod.mk.inj (mem_filter.mp hb).2).1
    exact congrArg (fun z : Wire n k => z.1) (e.val.injective (Prod.ext (h1.trans h2.symm) hz))
  simp

def overlapRate (k n j : ℕ) := (k:ℝ) / ↑(n - j)

theorem overlap (ha : regular A) {p : Occ n w} (hp : p.1 ∈ seen A)
    (hx : p ∉ A) (hn : A.card < n) :
    weight tag v (insert p A) ≤ overlapRate k n A.card * weight tag v A := by
  have hh : ((unused A).card:ℝ) * weight tag v (insert p A) ≤ weight tag v A * k := by
    rw [← hit_eq]
    rcases unused_port ha hx with h|h
    · exact second_chance tag v A h (distinct p) hp
    rw [hit_flip]
    exact second_chance tag v A h (distinct p).symm hp
  have hu : 0 < ((n-A.card:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hn
  rw [overlapRate,mul_comm,← mul_div_assoc,le_div_iff₀ hu,mul_comm]
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast unused_size A) (weight_nn _ _ _)).trans hh
end Codes.Simple.ParallelPairs
