module
public import Selection.MixedCell

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Dist Q}
  {W : (Fin k → Q) → ℝ} {L : Rate Q} {R : Rate (Config Q n)}
variable {q : Dist (Config Q n)} {ρ : Trial (Config Q n)} {v : Q → ℝ}
variable {K : Rate Q} {N m d : ℕ} {h δ s : ℝ}
variable {f : Config Q n → ℝ} {w : Links n d} {y : Config Q d}

theorem Dist.image_indicator {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    (p : Dist X) (v : X → Y) (y : Y) :
    p.image v y = ∑ x, p x * (if v x = y then 1 else 0) := by
  have he := p.image_E v (fun z => if z = y then 1 else 0)
  simpa [E,mul_ite] using he

theorem joint_transform {I : Type} [Fintype I] [DecidableEq I] {Y : Type} [Fintype Y]
    (u : I → Dist Q) (v : I → Q → Y) :
    (joint u).image (fun z i => v i (z i)) = joint (fun i => (u i).image (v i)) := by
  classical
  apply Dist.ext
  intro y
  rw [joint_apply]
  simp only [Dist.image_indicator,joint_apply]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun z _ => ?_
  simp only [prod_mul_distrib,Fintype.prod_boole,funext_iff]

theorem joint_hold (u : Fin k → Dist Q) (j : Fin k) (c : Q) :
    (joint u).image (fun z => Function.update z j c) =
    joint (Function.update u j (atom c)) := by
  let v := fun i : Fin k => fun x : Q => if i = j then c else x
  have he (z : Config Q k) : Function.update z j c = fun i => v i (z i) := by
    funext i
    by_cases h : i = j <;> simp [h,v]
  rw [funext he,joint_transform]
  apply congrArg joint
  funext i
  by_cases h : i = j
  · subst i
    rw [Function.update_self]
    apply Dist.ext_E
    intro f
    simp [Dist.image_E,Dist.atom_E,v]
  rw [Function.update_of_ne h]
  simpa only [v,h,ite_false] using! (u i).image_id

def held (W : (Fin k → Q) → ℝ) (j : Fin k) (c : Q) (y : Config Q k) :=
  W (Function.update y j c)

theorem slice_as_mean (W : (Fin k → Q) → ℝ) (u : Fin k → Dist Q) (j : Fin k) (c : Q) :
    slice W u j c = (joint u).E (held W j c) := by
  rw [slice,multi_eq,← joint_hold,Dist.image_E]
  rfl

omit [Fintype Q] in
theorem single_old (W : (Fin k → Q) → ℝ) (j : Fin k) (w : Links n k)
    (c : Q) (z : Config Q n) : singleMark W j w (Fin.cons c z) = held W j c (z ∘ w) := by
  rw [single_apply,old_cons,fresh_cons]
  rfl

theorem E_hit (w : Links n d) (z : Config Q n) (F : Config Q d → ℝ) :
    ∑ y, hit w y z * F y = F (z ∘ w) := by
  classical
  simp [hit,atom_apply,ite_mul]

def discrepancy (F : Config Q d → ℝ) (q : Dist (Config Q n)) (w : Links n d) (z : Config Q n) :=
  F (z ∘ w) - (productAt q w).E F

theorem discrepancy_ct (F : Config Q d → ℝ) (w : Links n d) (z : Config Q n) :
    Continuous fun q => discrepancy F q w z :=
  continuous_const.sub ((E_p_ct F).comp (productAt_ct w))

theorem discrepancy_sum (F : Config Q d → ℝ) (f : Config Q n → ℝ)
    (q : Dist (Config Q n)) (w : Links n d) :
    q.E (fun z => f z * discrepancy F q w z) =
    ∑ y, (q.E (fun z => f z * hit w y z) - q.E f * productAt q w y) * F y := by
  have he (z : Config Q n) : f z * F (z ∘ w) = ∑ y, f z * hit w y z * F y := by
    rw [← E_hit w z F,mul_sum]
    exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
  simp only [discrepancy,mul_sub,he,q.sub,q.right,sub_mul,sum_sub_distrib]
  rw [q.sum univ (fun z y => f z * hit w y z * F y)]
  simp only [Dist.E,mul_sum,sum_mul,mul_assoc]

theorem discrepancy_bound (f : Config Q n → ℝ) (q : Dist (Config Q n)) (w : Links n d)
    {F : Config Q d → ℝ} (h : ∀ y, |F y| ≤ b) :
    |q.E (fun z => f z * discrepancy F q w z)| ≤ b * ∑ y, cellWeight f w y q := by
  rw [discrepancy_sum,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
  rw [abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (h y) (abs_nonneg _)

end
end Selection

