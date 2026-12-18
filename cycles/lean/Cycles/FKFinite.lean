module
public import Cycles.Opening
public import Cycles.Rate
public import Cycles.Rules

@[expose] public section
namespace Cycles
noncomputable section
open MeasureTheory Filter Finset Real
open scoped Classical

instance ruleNonempty {C X : Type} [Fintype X] [Nonempty X] {s : ℕ} : Nonempty (Rule C X s) :=
  ⟨⟨fun _ => ⟨fun _ _ => Dist.uniform X, fun _ _ => measurable_const,
    fun _ _ _ _ _ => rfl⟩,fun _ _ _ _ _ => rfl⟩⟩

/-- Line-graph radius s with all endpoints is incidence radius 2s+1. -/
abbrev EdgeRule (s : ℕ) := Rule Unit Bool (2*s+1)

namespace Graph
variable (G : Graph) (q w : ℝ) {s : ℕ}

/-- The trial in equation (1.1), using the probability of opening an edge
and the component count of the actual threshold set. -/
def trial (P : Policy G.E Bool) :=
  (∫ z, ((∑ e, P.edgeTerm w z e) + log q * (G.k (P.chosen z):ℝ)) ∂labels G.E) / G.n

def ruleValue (p : EdgeRule s) := G.trial q w (p.use G.net)
def V_s (s : ℕ) := ⨆ p : EdgeRule s, G.ruleValue q w p

theorem trial_eq (P : Policy G.E Bool) :
    G.trial q w P = P.value (G.energy q w) / G.n := by
  have hm : Integrable (fun z => log q * (G.k (P.chosen z):ℝ)) (labels G.E) := (P.code.integrable (labels G.E)
    (fun y => (G.k (active y):ℝ))).const_mul (log q)
  have he : Integrable (fun z => (∑ i, (P.p z i).H) +
      log w * (P.chosen z).card) (labels G.E) :=
    (integrable_finsetSum _ (fun i _ => Dist.int_entropy _ (P.meas i))).add
      ((P.code.integrable _ (fun y => ((active y).card:ℝ))).const_mul _)
  rw [trial,Policy.value,integral_add (integrable_finsetSum _ fun i _ => P.int_edge w i) hm,
    P.edge_mean,← integral_add he hm]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  unfold Policy.payoff energy Policy.chosen
  ring

variable {q w}
theorem trial_le (hq : 1 < q) (hw : 0 < w) (P : Policy G.E Bool) : G.trial q w P ≤ G.P q w := by
  rw [trial_eq,Graph.P,← G.energy_partition (zero_lt_one.trans hq) hw]
  exact div_le_div_of_nonneg_right (P.upper _) G.n_pos.le

theorem V_le (hq : 1 < q) (hw : 0 < w) (p : EdgeRule s) : G.ruleValue q w p ≤ G.P q w :=
  G.trial_le hq hw _

theorem near_rule (hq : 1 < q) (hw : 0 < w) {d : ℕ} (hd : G.bounded d) (s : ℕ) (hs : 1 ≤ s) :
    ∃ p : EdgeRule s, G.P q w ≤ G.ruleValue q w p + constant q w d / log (2 + (s:ℝ)) := by
  obtain ⟨L,hc,he⟩ := G.scan_rate hq hw hd s hs
  let P := L.lift G.net.frame (2*s+1) hc
  have hp : P.Local G.net.frame (2*s+1) := L.lift_local _ _ hc
  refine ⟨Rule.extend (G := G.net) P hp,?_⟩
  rw [ruleValue,trial_eq,Rule.extend_value]
  exact he.trans_eq (by rw [show P.value (G.energy q w) = _ from L.lift_value _ _ hc _])

/-- Theorem 2, finite comparison. -/
theorem finite (hq : 1 < q) (hw : 0 < w) {d : ℕ} (hd : G.bounded d) (s : ℕ) (hs : 1 ≤ s) :
    0 ≤ G.P q w - G.V_s q w s ∧
      G.P q w - G.V_s q w s ≤ constant q w d / log (2 + (s:ℝ)) := by
  obtain ⟨p,hp⟩ := G.near_rule hq hw hd s hs
  have hu : ∀ p : EdgeRule s, G.ruleValue q w p ≤ G.P q w := G.V_le hq hw
  have hb : BddAbove (Set.range (fun p : EdgeRule s => G.ruleValue q w p)) :=
    ⟨_,Set.forall_mem_range.mpr hu⟩
  exact ⟨sub_nonneg.mpr (ciSup_le hu),sub_le_iff_le_add'.mpr
    (hp.trans (add_le_add (le_ciSup hb p) le_rfl))⟩

end Graph
end
end Cycles
