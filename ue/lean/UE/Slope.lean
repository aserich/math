module
public import UE.Occupancy

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
  {k n m l j h D : ℕ} {a b c t r p s ε δ : ℝ}
variable {F G : Board V} {S T : Finset V}
variable {P : UE.Dist V} {R : UE.Dist (Row V k)}
  {x : Table V m k} {y : Config V j}

def tilt (k : ℕ) (p : ℝ) := k * p^(k-1)

theorem tilt_mem (k : ℕ) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    tilt k p ∈ Set.Icc 0 (k:ℝ) :=
  ⟨mul_nonneg (by positivity) (pow_nonneg hp.1 _),
    mul_le_of_le_one_right (by positivity) (pow_le_one₀ hp.1 hp.2)⟩

theorem tilt_succ (k : ℕ) (p : ℝ) : tilt (k+1) p = p * tilt k p + p^k := by
  cases k with
  | zero => simp [tilt]
  | succ k =>
    unfold tilt
    rw [Nat.add_sub_cancel,Nat.add_sub_cancel,pow_succ]
    push_cast
    ring

theorem power_support (k : ℕ) (hp : 0 ≤ p) (ht : 0 ≤ t) :
    p^k + tilt k p * (t-p) ≤ t^k := by
  induction k with
  | zero => simp [tilt]
  | succ k ih =>
    have hh : p^k * (t-p) ≤ t^k * (t-p) := by
      rcases le_total p t with h|h
      · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp h _) (sub_nonneg.mpr h)
      exact mul_le_mul_of_nonpos_right (pow_le_pow_left₀ ht h _) (sub_nonpos.mpr h)
    rw [tilt_succ,pow_succ,pow_succ]
    linarith only [hh,mul_le_mul_of_nonneg_left ih hp]

theorem power_cost (k : ℕ) (hp : p ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hu : p - t ≤ s) (hs : 0 ≤ s) : p^k ≤ t^k + k * s := by
  have hh := tilt_mem k hp
  have he := (mul_le_mul_of_nonneg_left hu hh.1).trans (mul_le_mul_of_nonneg_right hh.2 hs)
  linarith only [power_support k hp.1 ht.1,he]

theorem volume_support (P : UE.Dist V) (k m j : ℕ) (hp : 0 ≤ p) :
    p^k + tilt k p * (volume P k m (j+1) - volume P k m j - p) ≤
      volume P k (m+1) j - volume P k m j := by
  rw [volume_edge,volume_unary]
  have hs := (iid (iid P k) m).mono fun x =>
    (iid P j).mono fun y => power_support (t := share P x y) k hp (rate_mem _ _).1
  simp only [Dist.add,Dist.left,Dist.sub,Dist.const] at hs
  exact hs

theorem volume_edge_mem (P : UE.Dist V) (k m j : ℕ) :
    volume P k (m+1) j - volume P k m j ∈ Set.Icc (0:ℝ) 1 := by
  rw [volume_edge]
  refine Dist.bounds _ fun x => Dist.bounds _ fun y => ?_
  have h : share P x y ∈ Set.Icc (0:ℝ) 1 := rate_mem _ _
  exact ⟨pow_nonneg h.1 _,pow_le_one₀ h.1 h.2⟩

theorem volume_unary_mem (P : UE.Dist V) (k m j : ℕ) :
    volume P k m (j+1) - volume P k m j ∈ Set.Icc (0:ℝ) 1 := by
  rw [volume_unary]
  exact Dist.bounds _ fun _ => Dist.bounds _ fun _ => rate_mem _ _

theorem step_many {F : ℕ → ℝ} (h : ∀ j, F (j+1) - F j ∈ Set.Icc (0:ℝ) 1)
    (j l : ℕ) : F (j+l) - F j ∈ Set.Icc (0:ℝ) (l:ℝ) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [← Nat.add_assoc,Nat.cast_succ]
    exact ⟨by linarith only [ih.1,(h (j+l)).1],by linarith only [ih.2,(h (j+l)).2]⟩

theorem rows_many (P : UE.Dist V) (k m j l : ℕ) :
    volume P k (m+l) j - volume P k m j ∈ Set.Icc 0 (l:ℝ) :=
  step_many (F := fun m => volume P k m j) (fun m => volume_edge_mem P k m j) m l

theorem unary_many (P : UE.Dist V) (k m j l : ℕ) :
    volume P k m (j+l) - volume P k m j ∈ Set.Icc 0 (l:ℝ) :=
  step_many (volume_unary_mem P k m) j l

end
end UE

