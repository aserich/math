module
public import Selection.Bridge

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S X Y : Type} {L K : Rate S} {a b s C D B : ℝ} {f g : (S → ℝ) → ℝ}

variable [Fintype X] {α : X → S} {p : Dist X} {v : S → ℝ} {F : Dist X → ℝ}

def lik (p : Dist X) (α : X → S) (v : S → ℝ) := p.E (v ∘ α)
def postAt (p : Dist X) (α : X → S) (v : S → ℝ) :=
  posterior p ((p : X → ℝ) * (v ∘ α))
def readTest (p : Dist X) (α : X → S) (F : Dist X → ℝ) (v : S → ℝ) :=
  weighted p F ((p : X → ℝ) * (v ∘ α))

theorem lik_nn (p : Dist X) (α : X → S) (hv : 0 ≤ v) : 0 ≤ lik p α v :=
  p.nonneg fun x => hv (α x)

theorem lik_post (p : Dist X) (α : X → S) (hv : 0 ≤ v) (x : X) :
    lik p α v * postAt p α v x = p x * v (α x) :=
  post_mul p (mul_nonneg p.nn (show 0 ≤ v ∘ α from fun _ => hv _)) x

theorem lik_post_E (p : Dist X) (α : X → S) (hv : 0 ≤ v) (f : X → ℝ) :
    lik p α v * (postAt p α v).E f = p.E (fun x => v (α x) * f x) :=
  post_E_mul p (show 0 ≤ v ∘ α from fun _ => hv _) _

theorem readTest_eq (p : Dist X) (α : X → S) (F : Dist X → ℝ) (hv : 0 ≤ v) :
    readTest p α F v = lik p α v * F (postAt p α v) :=
  weighted_eq _ _ (mul_nonneg p.nn (show 0 ≤ v ∘ α from fun _ => hv _))

theorem ref_update (r : Valid L b) (p : Dist X) (α : X → S) (h : Continuous F) :
    av (update p (pull L α)) F = refMean L (readTest p α F) := by
  rw [(r.pull α).update_test p h,project_observe]
  rfl

theorem ref_cost (L : Rate S) (p : Dist X) (α : X → S) :
    cost p (pull L α) = refMean L (fun v => lik p α v * log (lik p α v)) :=
  project_observe L α p score

variable [Fintype S]

theorem lik_mod (p : Dist X) (α : X → S) : Moderate (lik p α) :=
  Moderate.average p (F := fun i v => v (α i)) fun _ => mod_coord _

theorem read_mul_bound (p : Dist X) (α : X → S) (v : S → ℝ) :
    vol ((p : X → ℝ) * (v ∘ α)) ≤ vol v := by
  have he (i : X) : |(p i * v (α i))| ≤ p i * vol v := by
    rw [abs_mul,abs_of_nonneg (p.nn _)]
    exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun j => |v j|)
      (fun _ _ => abs_nonneg _) (mem_univ _)) (p.nn _)
  exact (sum_le_sum fun i _ => he i).trans_eq (p.const _)

theorem read_growth {G : (X → ℝ) → ℝ} (p : Dist X) (α : X → S) (h : Growth G) :
    Growth fun v => G ((p : X → ℝ) * (v ∘ α)) := by
  obtain ⟨C,hC,hc⟩ := h.quad
  have he : Continuous fun v : S → ℝ => v ∘ α := continuous_pi fun _ => continuous_apply _
  exact ⟨h.ct.comp (continuous_const.mul he),C,hC,fun hU v hv =>
    hc hU ((read_mul_bound p α v).trans hv)⟩

theorem test_growth (p : Dist X) (α : X → S) (h : Continuous F) :
    Growth (readTest p α F) := read_growth _ _ (growth_weighted _ h)

theorem lik_growth (p : Dist X) (α : X → S) :
    Growth fun v => lik p α v * log (lik p α v) := read_growth _ _ growth_score

end
end Selection

