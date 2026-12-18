module
public import Cycles.PortTrial

@[expose] public section
namespace Cycles.System
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

variable {b s d : ℕ} {D : ℝ} {G H : System b} {i : G.V} {j : H.V}
    {R : G.net.Node → H.net.Node → Prop}

variable (G)

/-- Each ordered slot receives one share, so a repeated variable
collects multiple shares from its factor. -/
def share (f : G.A → ℝ) (i : G.V) :=
  ∑ t ∈ G.legs i, f t.1 / (G.mark t.1).arity

theorem share_total (f : G.A → ℝ) : ∑ i, G.share f i = ∑ a, f a := by
  simp only [share,legs,sum_filter]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ite_true]
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro a _
  dsimp only
  have hp : (0:ℝ) < (G.mark a).arity := by exact_mod_cast (G.mark a).pos
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_div_cancel₀ _ hp.ne'

theorem share_bound (h : G.Admissible d D) (y : G.V → Spin b) (i : G.V) :
    |G.share (G.term y) i| ≤ (d:ℝ)*|D| := by
  have he (t : G.Leg) (ht : t ∈ G.legs i) :
      |G.term y t.1 / (G.mark t.1).arity| ≤
        (if t.1 ∈ G.net.incident i then |D| / (G.mark t.1).arity else 0) := by
    rw [ite_eq_left (leg_inc ht),abs_div,abs_of_nonneg (by positivity : (0:ℝ) ≤ (G.mark t.1).arity)]
    exact div_le_div_of_nonneg_right ((h.bound _ _).trans (le_abs_self D)) (by positivity)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum he).trans ?_)
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (by
    intro t _ _; split <;> positivity)).trans ?_
  rw [Fintype.sum_sigma]
  have ha (a : G.A) : (∑ _ : Fin (G.mark a).arity, if a ∈ G.net.incident i
      then |D| / (G.mark a).arity else 0) = if a ∈ G.net.incident i then |D| else 0 := by
    have hp : (0:ℝ) < (G.mark a).arity := by exact_mod_cast (G.mark a).pos
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    split
    · exact mul_div_cancel₀ _ hp.ne'
    · exact mul_zero _
  simp only [ha,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.degree i) (abs_nonneg _)

namespace PortTrial

variable (q : PortTrial b s)

def localScore (i : G.V) (o : G.Orders) (w : Sample G.V) :=
  ((q.use G o).p w i).H + G.share (G.term ((q.use G o).output w)) i

theorem int_local (i : G.V) (o : G.Orders) :
    Integrable (q.localScore G i o) (labels G.V) :=
  (Dist.int_entropy _ ((q.use G o).meas i)).add
    ((q.use G o).code.integrable _ (fun y => G.share (G.term y) i))

theorem meas_local (i : G.V) (o : G.Orders) : Measurable (q.localScore G i o) :=
  (Dist.meas_entropy ((q.use G o).meas i)).add
    ((q.use G o).code.meas (fun y => G.share (G.term y) i))

theorem local_bound (h : G.Admissible d D) (i : G.V) (o : G.Orders) (w : Sample G.V) :
    |q.localScore G i o w| ≤ bound b d D := by
  have ha := ((q.use G o).p w i).H_le
  rw [show Fintype.card (Spin b) = b+1 from Fintype.card_fin _,Nat.cast_succ] at ha
  exact (abs_add_le ..).trans (add_le_add (by rw [abs_of_nonneg (Dist.H_nonneg _)]; exact ha)
    (G.share_bound h _ _))

def root (x : Root b) :=
  x.graph.portLaw.E (fun o => ∫ w, q.localScore x.graph x.root o w ∂labels x.graph.V)

theorem root_bound (h : G.Admissible d D) (i : G.V) : |q.root ⟨G,i⟩| ≤ bound b d D := by
  apply Dist.abs_bound
  intro o
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans
    ((integral_mono (q.int_local G i o).norm (integrable_const _)
      (fun z => by rw [Real.norm_eq_abs]; exact q.local_bound G h i o z)).trans_eq (by simp))

theorem at_root : q.value G = G.sample.avg q.root := by
  change _ = (Dist.uniform G.V).E (fun i =>
    G.portLaw.E (fun o => ∫ z, q.localScore G i o z ∂labels G.V))
  rw [Dist.swap]
  apply Dist.eq
  intro o
  rw [Dist.uniform_E,← integral_finsetSum _ (fun i _ => q.int_local G i o),Policy.value]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  simp only [localScore,sum_add_distrib,G.share_total,Policy.payoff,energy]

end PortTrial
end
end Cycles.System
