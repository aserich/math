module
public import Selection.Moderate

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S X Y : Type} {L K : Rate S} {a b s C D B : ℝ} {f g : (S → ℝ) → ℝ}

variable [Fintype S] [Fintype X]

theorem Valid.ref_abs (r : Valid L b) (hf : Moderate f)
    (h : refMean L (fun v => f v ^ 2) ≤ D) :
    refMean L (fun v => |f v|) ≤ √D := by
  let m := refMean L (fun v => |f v|)
  have hh := r.ref_le ((hf.abs.left (2*m)).growth.sub (growth_const (m^2))) hf.sq
    (fun v _ => by nlinarith [sq_nonneg (|f v| - m),sq_abs (f v)])
  rw [r.ref_sub (hf.abs.left _).growth (growth_const _),r.ref_const,r.ref_left hf.abs.ct] at hh
  apply Real.le_sqrt_of_sq_le
  unfold m at hh
  linarith

theorem Valid.ref_cauchy (r : Valid L b) (hf : Moderate f) (hg : Moderate g)
    (hC : 0 < C) (h1 : refMean L (fun v => f v ^ 2) ≤ C)
    (h2 : refMean L (fun v => g v ^ 2) ≤ D) :
    refMean L (fun v => f v * g v) ≤ √(C*D) := by
  let m := refMean L (fun v => f v * g v)
  have he (x : ℝ) : 2*x*m ≤ x^2 * C + D := by
    have hh := r.ref_le ((hf.mul hg).left (2*x)) ((hf.sq.left (x^2)).add hg.sq)
      (fun v _ => by nlinarith [sq_nonneg (x*f v - g v)])
    rw [r.ref_left (hf.mul hg).ct,r.ref_add (hf.sq.left _) hg.sq,r.ref_left hf.sq.ct] at hh
    exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)) h2)
  have h := he (m / C)
  field_simp at h
  apply Real.le_sqrt_of_sq_le
  change m^2 ≤ _
  linarith

theorem Valid.ref_second (r : Valid L b) (p : Dist X)
    {F : X → (S → ℝ) → ℝ} (h : ∀ i, Moderate (F i)) :
    refMean L (fun v => (p.E fun i => F i v)^2) =
      p.E fun i => p.E fun j => refMean L fun v => F i v * F j v := by
  let H := fun i j v => F i v * F j v
  have hh (i j) : Growth (H i j) := (h i).mul (h j)
  have he (v) : (p.E fun i => F i v)^2 = p.E fun i => p.E fun j => H i j v := by
    rw [sq,p.mul_E p]
  rw [funext he,r.ref_average p (F := fun i v => p.E fun j => H i j v)
    (fun i => Growth.average p (hh i))]
  exact p.eq fun i => r.ref_average p (hh i)

theorem Valid.ref_square_le (r : Valid L b) (p : Dist X)
    {F : X → (S → ℝ) → ℝ} (h : ∀ i, Moderate (F i))
    (hC : ∀ i, refMean L (fun v => F i v ^ 2) ≤ C) :
    refMean L (fun v => (p.E fun i => F i v)^2) ≤ C := by
  refine (r.ref_le (Moderate.average p h).sq
    (Growth.average p (F := fun i v => F i v^2) fun i => (h i).sq)
    (fun _ _ => p.jensen_sq _)).trans ?_
  rw [r.ref_average _ (F := fun i v => F i v^2) (fun i => (h i).sq)]
  exact (p.mono hC).trans_eq (p.const _)

theorem Valid.ref_marginal_sq (r : Valid L b) (hm : mass L ≤ B)
    (p : Dist X) (α : X → S) :
    refMean L (fun v => (p.E fun x => v (α x))^2) ≤ replicaCap b B := by
  apply r.ref_square_le p (F := fun x v => v (α x)) (fun x => mod_coord _)
  intro x
  simp only [pow_two,r.replica]
  exact r.replica_bound hm _ _

theorem Valid.ref_marginal (r : Valid L b) (p : Dist X) (α : X → S) :
    refMean L (fun v => p.E fun x => v (α x)) = 1 := by
  rw [r.ref_average p (F := fun x v => v (α x)) (fun x => growth_coord _)]
  simp only [r.ref_one,p.const]

theorem ref_pair_diff (r : Valid L b) (x y i j : S) :
    refMean L (fun v => (v x - v y) * (v i - v j)) =
      (exp (gram L x i) - exp (gram L x j)) -
      (exp (gram L y i) - exp (gram L y j)) := by
  have he (v : S → ℝ) : (v x - v y) * (v i - v j) =
      (v x * v i - v x * v j) - (v y * v i - v y * v j) := by ring
  have h (z t : S) := (mod_coord z).mul (mod_coord t)
  rw [funext he,r.ref_sub ((h x i).sub (h x j)) ((h y i).sub (h y j)),
    r.ref_sub (h x i) (h x j),r.ref_sub (h y i) (h y j),
    r.replica,r.replica,r.replica,r.replica]

end
end Selection

