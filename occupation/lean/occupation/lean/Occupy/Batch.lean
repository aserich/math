module
public import Occupy.Prefactor

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
variable {r s d : ℕ} {u x y z c t : ℝ}

structure Params (r s d : ℕ) : Prop where
  hr : 0 < r
  hs : 0 < s
  hk : 3 ≤ r+s
  hd2 : 2 ≤ d

theorem Params.hd (P : Params r s d) : 0 < d := lt_of_lt_of_le (by decide) P.hd2

/-- All admissible sizes. The two sides of the assignment have
    a and b labels. The number of factors is m. -/
structure Batch (r s d : ℕ) where
  a : ℕ
  b : ℕ
  m : ℕ
  hm : 0 < m
  one : d*a = m*r
  zero : d*b = m*s

def large (r s d : ℕ) : Filter (Batch r s d) := comap Batch.m atTop

def Batch.n (A : Batch r s d) := A.a + A.b

theorem Batch.balance (A : Batch r s d) : d*A.n = A.m*(r+s) := by
  rw [Batch.n,Nat.mul_add,A.one,A.zero,Nat.mul_add]

theorem Batch.ones (A : Batch r s d) : (d:ℝ)*A.a = A.m*(r:ℝ) := by exact_mod_cast A.one
theorem Batch.zeros (A : Batch r s d) : (d:ℝ)*A.b = A.m*(s:ℝ) := by exact_mod_cast A.zero
theorem Batch.size (A : Batch r s d) : (d:ℝ)*A.n = A.m*((r:ℝ)+s) := by
  exact_mod_cast A.balance

theorem Batch.mpos (A : Batch r s d) : (0:ℝ) < A.m := by exact_mod_cast A.hm

theorem Batch.bal_total (A : Batch r s d) :
    d * total A.a A.b = A.m * total r s := by
  rw [← total_scale (by positivity) (by positivity) (by positivity), A.ones,A.zeros,
      total_scale (by positivity) (by positivity) (by positivity)]

theorem Batch.apos (A : Batch r s d) (hr : 0 < r) : 0 < A.a := by
  have := Nat.mul_pos A.hm hr
  rw [← A.one] at this
  exact Nat.pos_of_mul_pos_left this

theorem Batch.bpos (A : Batch r s d) (hs : 0 < s) : 0 < A.b := by
  have := Nat.mul_pos A.hm hs
  rw [← A.zero] at this
  exact Nat.pos_of_mul_pos_left this

theorem Batch.npos (A : Batch r s d) (hr : 0 < r) : 0 < A.n :=
  (A.apos hr).trans_le (Nat.le_add_right _ _)

theorem large_nonempty (hd : 0 < d) : (large r s d).NeBot := by
  apply comap_neBot_iff.mpr
  intro t ht
  obtain ⟨i,hi⟩ := mem_atTop_sets.mp ht
  refine ⟨⟨(i+1)*r,(i+1)*s,d*(i+1),by positivity,by ring,by ring⟩,hi _ ?_⟩
  exact (Nat.le_succ i).trans (Nat.le_mul_of_pos_left _ hd)

theorem large_iff {p : Batch r s d → Prop} :
    (∀ᶠ A in large r s d, p A) ↔ ∃ M, ∀ A, M ≤ A.m → p A := by
  rw [large,eventually_comap,eventually_atTop]
  exact ⟨fun ⟨M,hM⟩ => ⟨M,fun A h => hM _ h A rfl⟩,
    fun ⟨M,hM⟩ => ⟨M,fun t h A e => hM A (e.symm ▸ h)⟩⟩

theorem many (r s d : ℕ) : Tendsto Batch.m (large r s d) atTop := tendsto_comap

theorem manyR (r s d : ℕ) :
    Tendsto (fun A => (A.m:ℝ)) (large r s d) atTop :=
  tendsto_natCast_atTop_atTop.comp (many r s d)

theorem many_a (hr : 0 < r) (hd : 0 < d) :
    Tendsto Batch.a (large r s d) atTop := by
  apply tendsto_atTop.mpr
  intro M
  refine large_iff.mpr ⟨d*M,fun A h => Nat.le_of_mul_le_mul_left ?_ hd⟩
  rw [A.one]
  exact h.trans (Nat.le_mul_of_pos_right _ hr)

theorem many_b (hs : 0 < s) (hd : 0 < d) :
    Tendsto Batch.b (large r s d) atTop := by
  apply tendsto_atTop.mpr
  intro M
  refine large_iff.mpr ⟨d*M,fun A h => Nat.le_of_mul_le_mul_left ?_ hd⟩
  rw [A.zero]
  exact h.trans (Nat.le_mul_of_pos_right _ hs)

theorem many_n (hr : 0 < r) (hd : 0 < d) :
    Tendsto Batch.n (large r s d) atTop :=
  tendsto_atTop_mono (fun A => Nat.le_add_right _ A.b) (many_a hr hd)

theorem many_nR (hr : 0 < r) (hd : 0 < d) :
    Tendsto (fun A => (A.n:ℝ)) (large r s d) atTop :=
  tendsto_natCast_atTop_atTop.comp (many_n hr hd)

end
end Occupy
