module
public import UE.Roof

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
  {k n m l j h D : ℕ} {a b c t r p s ε δ : ℝ}
variable {F G : Board V} {S T : Finset V}
variable {P : UE.Dist V} {R : UE.Dist (Row V k)}
  {x : Table V m k} {y : Config V j}

theorem volume_ceil (hp : Flat P n) (k m j : ℕ) :
    volume P k m j ≤ m + (j:ℝ) - n + n * exp (-((j:ℝ)/n)) := by
  have ht := (rows_many P k 0 j m).2
  rw [zero_add,volume_initial hp] at ht
  linarith only [ht,mul_le_mul_of_nonneg_left (hit_upper hp.pos j)
    (Nat.cast_nonneg (α := ℝ) n)]

/-- A common affine majorant for the empty-bin initial condition. -/
def Ceiling (k : ℕ) (c b : ℝ) :=
  ∀ p : ℝ, p ∈ Set.Icc (0:ℝ) 1 → c*p^k ≤ price p + b

theorem volume_roof (hp : Flat P n) (hc : Ceiling k c b) (j : ℕ) :
    volume P k 0 j ≤ roof n k c 0 j + n * b := by
  have hn : (0:ℝ) < n := by exact_mod_cast hp.pos
  have ht := div_nonneg (Nat.cast_nonneg (α := ℝ) j) hn.le
  let t := (j:ℝ)/n
  have hu : 1 - exp (-t) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr ht)),
      sub_le_self _ (exp_pos _).le⟩
  have he := slab_le n k c 0 j hu
  have hh := volume_ceil hp k 0 j
  have hj : (n:ℝ) * t = j := by unfold t;field_simp
  rw [Nat.cast_zero] at he hh
  change _ ≤ 0 + (j:ℝ) - n + n * exp (-t) at hh
  linarith only [hh,he,congrArg ((n:ℝ)*·) (exp_touch t),hj,
    congrArg (exp (-t) * ·) hj, mul_le_mul_of_nonneg_left (hc _ hu) hn.le]

theorem volume_late (hp : Flat P n) (ha : exp (-a) ≤ 1 - c + b)
    (hj : a * n ≤ (j:ℝ)) (k m : ℕ) :
    volume P k m j ≤ roof n k c m j + n * b := by
  have hn : (0:ℝ) < n := by exact_mod_cast hp.pos
  have ht := (Real.exp_le_exp.mpr (neg_le_neg ((le_div_iff₀ hn).mpr hj))).trans ha
  have he := slab_le n k c m j (show (1:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩)
  rw [one_pow] at he
  linarith only [he,volume_ceil hp k m j,mul_le_mul_of_nonneg_left ht hn.le]

end
end UE

