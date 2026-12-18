module
public import UE.Plane

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {k n m l j h D : ℕ} {a b c t r p s ε δ : ℝ} {F G : ℕ → ℝ}

def slab (n k : ℕ) (c : ℝ) (m j : ℕ) (p : ℝ) := p*j + (m-c*n)*p^k

theorem slab_max (n k : ℕ) (c : ℝ) (m j : ℕ) :
    ∃ p ∈ Set.Icc (0:ℝ) 1, ∀ q ∈ Set.Icc (0:ℝ) 1, slab n k c m j q ≤ slab n k c m j p :=
  isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one)
    (show Continuous (slab n k c m j) from by
      unfold slab
      exact (continuous_id.mul continuous_const).add
        (continuous_const.mul (continuous_id.pow k))).continuousOn

def roof (n k : ℕ) (c : ℝ) (m j : ℕ) :=
  slab n k c m j (Classical.choose (slab_max n k c m j))

theorem slab_le (n k : ℕ) (c : ℝ) (m j : ℕ) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    p*j + (m-c*n)*p^k ≤ roof n k c m j :=
  (Classical.choose_spec (slab_max n k c m j)).2 p hp

theorem roof_eq (n k : ℕ) (c : ℝ) (m j : ℕ) :
    ∃ p ∈ Set.Icc (0:ℝ) 1, roof n k c m j = p*j + (m-c*n)*p^k :=
  ⟨_,(Classical.choose_spec (slab_max n k c m j)).1,rfl⟩

theorem roof_dm (n k : ℕ) (c : ℝ) (m j : ℕ) :
    roof n k c (m+1) j - roof n k c m j ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · obtain ⟨u,hu,he⟩ := roof_eq n k c m j
    have hh := slab_le n k c (m+1) j hu
    rw [Nat.cast_succ] at hh
    linarith only [hh,he,pow_nonneg hu.1 k]
  obtain ⟨u,hu,he⟩ := roof_eq n k c (m+1) j
  rw [Nat.cast_succ] at he
  linarith only [slab_le n k c m j hu,he,pow_le_one₀ hu.1 hu.2 (n := k)]

theorem roof_mono (n k : ℕ) (c : ℝ) (m j : ℕ) :
    roof n k c m j ≤ roof n k c m (j+1) := by
  obtain ⟨u,hu,he⟩ := roof_eq n k c m j
  have hh := slab_le n k c m (j+1) hu
  rw [Nat.cast_succ] at hh
  linarith only [hh,he,hu.1]

theorem roof_far (n k : ℕ) (c : ℝ) (m j : ℕ) (hp : 0 ≤ p) (hh : 0 < h) :
    p^k + tilt k p * ((roof n k c m (j+h) - roof n k c m j) / h - p) ≤
      roof n k c (m+1) (j+h) - roof n k c m (j+h) := by
  obtain ⟨u,hu,he⟩ := roof_eq n k c m (j+h)
  have he' := slab_le n k c (m+1) (j+h) hu
  push_cast at he he'
  have hl : (roof n k c m (j+h) - roof n k c m j) / h ≤ u := by
    rw [div_le_iff₀ (by positivity : 0 < (h:ℝ))]
    linarith only [he,slab_le n k c m j hu]
  have ht : 0 ≤ tilt k p := mul_nonneg (by positivity) (pow_nonneg hp _)
  linarith only [he,he',power_support k hp hu.1,mul_le_mul_of_nonneg_left hl ht]

theorem roof_final (hm : (m:ℝ) ≤ c*n) (hD : 0 < D) (k : ℕ) :
    sweep D (roof n k c m) 0 ≤ D := by
  have hh : ∀ i ∈ range D, roof n k c m (0+i) ≤ D := by
    intro i hi
    rw [Nat.zero_add]
    obtain ⟨u,hu,he⟩ := roof_eq n k c m i
    have ht : (i:ℝ) ≤ D := by exact_mod_cast (mem_range.mp hi).le
    linarith only [he,ht,mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) i) hu.2,
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hm) (pow_nonneg hu.1 k)]
  rw [sweep,div_le_iff₀ (by positivity : (0:ℝ) < D)]
  simpa using sum_le_sum (s := range D) hh

end
end UE

