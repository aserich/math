module
public import UE.Scalar

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
  {k n m l j h D : ℕ} {a b c t r p s ε δ : ℝ}
variable {F G : Board V} {S T : Finset V}
variable {P : UE.Dist V} {R : UE.Dist (Row V k)}
  {x : Table V m k} {y : Config V j}

theorem sweep_mono {F' : ℕ → ℝ} (hD : 0 < D) (hf : ∀ i, F' i ≤ F' (i+1)) (j : ℕ) :
    F' j ≤ sweep D F' j := by
  have he : (0:ℝ) < D := by positivity
  rw [sweep,le_div_iff₀ he]
  have hu := sum_le_sum (s := range D) (fun i _ =>
    monotone_nat_of_le_succ hf (Nat.le_add_right j i))
  simpa [mul_comm] using hu

theorem sweep_cost (P : UE.Dist V) (k m j : ℕ) (hD : 0 < D) :
    sweep D (volume P k m) j ≤ volume P k m j + D := by
  refine (sweep_bounds (a := volume P k m j) hD ?_).2
  intro i hi
  have he := unary_many P k m j i
  constructor
  · exact sub_nonneg.mp he.1
  have ht : (i:ℝ) ≤ D := by exact_mod_cast (mem_range.mp hi).le
  linarith only [he.2,ht]

theorem volume_plane (hu : Flat P n) (hn : 1 < n) (hp : p ∈ Set.Ico (0:ℝ) 1)
    (hk : 0 < k) (hD : 0 < D) (m j : ℕ) :
    p*j - n*price p - 1 + m*(p^k - (k:ℝ)/D) ≤ sweep D (volume P k m) j := by
  induction m generalizing j with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero]
    refine le_trans ?_ (sweep_mono hD (fun i => sub_nonneg.mp
      (volume_unary_mem P k 0 i).1) j)
    rw [volume_initial hu]
    exact hit_plane hn hp.2 _
  | succ m ih =>
    have hv := sweep_support (F := volume P k m) (G := volume P k (m+1))
      (h := k) hD (volume_edge_mem P k m)
      (fun i => volume_support_far P k m i hp.1 hk) j
    have hz := (lift_le ⟨hp.1,hp.2.le⟩ (le_refl k) hk (ih j) (ih (j+k))).trans hv
    have he : ((p * ((j+k:ℕ):ℝ) - n*price p - 1 + m*(p^k - (k:ℝ)/D)) -
        (p*j - n*price p - 1 + m*(p^k - (k:ℝ)/D))) / k = p := by
      rw [div_eq_iff (by positivity : (k:ℝ) ≠ 0)]
      push_cast
      ring
    rw [liftStep,he,sub_self,mul_zero] at hz
    rw [Nat.cast_succ]
    linarith only [hz]

theorem hall_lower (hu : Flat P n) (hn : 1 < n) (hp : p ∈ Set.Ico (0:ℝ) 1)
    (hk : 0 < k) (hD : 0 < D) (m : ℕ) :
    m*p^k - n*price p - (1 + D + m * ((k:ℝ)/D)) ≤ volume P k m 0 := by
  have he := (volume_plane hu hn hp hk hD m 0).trans (sweep_cost P k m 0 hD)
  rw [Nat.cast_zero] at he
  linarith only [he]

end
end UE

