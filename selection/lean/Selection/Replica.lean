module
public import Selection.Paired

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S X Y : Type} {L K : Rate S} {a b s C D B : ℝ} {f g : (S → ℝ) → ℝ}

/-- Expectation under the common reference law of the likelihood vector. -/
def refMean (L : Rate S) (f : (S → ℝ) → ℝ) := observe L f 1
def gram (L : Rate S) (i j : S) := L fun v => (v i - 1) * (v j - 1)

theorem Regular.steps_pair (r : Regular L) (i j : S) (d : ℕ) (u : S → ℝ) :
    steps L d (fun v => v i * v j) u = u i * u j * L (fun v => v i * v j)^d := by
  let G := fun v : S → ℝ => v i * v j
  have hc : Continuous G := (continuous_apply i).mul (continuous_apply j)
  have he (w : Fin d → S → ℝ) : (u * word w) i * (u * word w) j =
      u i * u j * ∏ l, G (w l) := by
    simp only [Pi.mul_apply,word,G,prod_mul_distrib]
    ring
  rw [steps,funext he,(r.batch_reg d).left (f := fun w => ∏ l, G (w l)) _
    (continuous_finsetProd _ fun l _ => hc.comp (continuous_apply _)),batch_pow r hc]

theorem Regular.evolve_pair (r : Regular L) (i j : S) (u : S → ℝ) :
    evolve L (fun v => v i * v j) u = u i * u j * exp (L fun v => v i * v j) := by
  rw [evolve,← (exp_series (L fun v => v i * v j)).tsum_eq,← tsum_mul_left]
  exact tsum_congr fun d => by rw [series,r.steps_pair, mul_div_assoc]

theorem Regular.gram_eq (r : Regular L) (i j : S) :
    gram L i j = -mass L + ((L (fun v => 1 - v i) + L (fun v => 1 - v j)) +
      L (fun v => v i * v j)) := by
  let F := fun _ : S → ℝ => (-1:ℝ)
  let A := fun v : S → ℝ => 1 - v i
  let B := fun v : S → ℝ => 1 - v j
  let G := fun v : S → ℝ => v i * v j
  have hc : Continuous A := continuous_const.sub (continuous_apply i)
  have hd : Continuous B := continuous_const.sub (continuous_apply j)
  have hg : Continuous G := (continuous_apply i).mul (continuous_apply j)
  have he : gram L i j = L (fun v => F v + ((A v + B v) + G v)) :=
    congrArg L (funext fun v => by unfold F A B G;ring)
  rw [he,r.add (f := F) (g := fun v => A v + B v + G v) continuous_const
    ((hc.add hd).add hg),r.add (f := fun v => A v + B v) (hc.add hd) hg,r.add hc hd]
  unfold F A B G
  rw [r.const,neg_one_mul]

theorem Regular.replica (r : Regular L) (i j : S) :
    refMean L (fun v => v i * v j) = exp (gram L i j) := by
  rw [refMean,observe,one_mul,r.evolve_pair,r.gram_eq,exp_add,exp_add,exp_add]
  rfl

theorem Regular.ref_one (r : Regular L) (i : S) :
    refMean L (fun v => v i) = 1 := r.observe_probe 1 i

theorem gram_add (L K : Rate S) (i j : S) :
    gram (L+K) i j = gram L i j + gram K i j := rfl

theorem sub_one_abs (hb : 1 ≤ b) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) b) :
    |x - 1| ≤ b := by rw [abs_le];constructor <;> linarith [hx.1,hx.2]

theorem Valid.gram_bound (r : Valid L b) (i j : S) :
    |gram L i j| ≤ b^2 * mass L := by
  refine Supports.bound r.supp r.toRules (((continuous_apply i).sub continuous_const).mul
    ((continuous_apply j).sub continuous_const)) ?_
  intro v hv
  change |(v i - 1) * (v j - 1)| ≤ _
  rw [abs_mul,sq]
  exact mul_le_mul (sub_one_abs r.ge (hv i)) (sub_one_abs r.ge (hv j))
    (abs_nonneg _) (zero_le_one.trans r.ge)

def replicaCap (b B : ℝ) := exp (b^2 * B)

theorem replicaCap_pos (b B : ℝ) : 0 < replicaCap b B := exp_pos _

theorem Valid.replica_bound (r : Valid L b) (h : mass L ≤ B) (i j : S) :
    exp (gram L i j) ≤ replicaCap b B :=
  Real.exp_le_exp.mpr ((le_abs_self _).trans ((r.gram_bound _ _).trans
    (mul_le_mul_of_nonneg_left h (sq_nonneg _))))

theorem exp_support (x y : ℝ) : exp x - exp y ≤ exp x * (x-y) := by
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y-x)) (exp_pos x).le
  rw [← exp_add,add_sub_cancel] at he
  linarith

theorem exp_lip {x y : ℝ} (hx : exp x ≤ C) (hy : exp y ≤ C) :
    |exp x - exp y| ≤ C * |x-y| := by
  have h (u v : ℝ) (hu : exp u ≤ C) : exp u - exp v ≤ C * |u-v| := by
    refine (exp_support u v).trans ?_
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (exp_pos _).le).trans
      (mul_le_mul_of_nonneg_right hu (abs_nonneg _))
  exact abs_sub_le_iff.mpr ⟨h x y hx,by rw [abs_sub_comm x]; exact h y x hy⟩

end
end Selection

