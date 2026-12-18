module
public import Cycles.SpinBalls
public import Cycles.SpinFinite
public import Cycles.Limit

@[expose] public section
namespace Cycles.System
noncomputable section
open MeasureTheory Real Finset Filter Topology
open scoped Classical

variable {b s d : ℕ} {D : ℝ} (G : System b) (p : Trial b s)

/-- Each variable receives the equal share of each incident factor. -/
def localValue (i : G.V) (z : Sample G.V) :=
  let P := p.use G.net
  (P.p z i).H + ∑ a ∈ G.net.incident i, G.term (P.output z) a / (G.net.scope a).card

def rootValue (p : Trial b s) (x : Root b) :=
  ∫ z, x.graph.localValue p x.root z ∂labels x.graph.V

theorem meas_local (i : G.V) : Measurable (G.localValue p i) := by
  let P := p.use G.net
  exact (Dist.meas_entropy (P.meas i)).add
    (P.code.meas (fun y => ∑ a ∈ G.net.incident i, G.term y a / (G.net.scope a).card))

theorem int_local (i : G.V) : Integrable (G.localValue p i) (labels G.V) := by
  let P := p.use G.net
  exact (Dist.int_entropy _ (P.meas i)).add
    (P.code.integrable _ (fun y => ∑ a ∈ G.net.incident i, G.term y a / (G.net.scope a).card))

def bound (b d : ℕ) (D : ℝ) := (b:ℝ)+1 + (d:ℝ)*|D|

theorem local_bound (h : G.Admissible d D) (i : G.V) (z : Sample G.V) :
    |G.localValue p i z| ≤ bound b d D := by
  let P := p.use G.net
  have he (a : G.A) : |G.term (P.output z) a / (G.net.scope a).card| ≤ |D| := by
    rw [abs_div,abs_of_nonneg (by positivity : (0:ℝ) ≤ (G.net.scope a).card)]
    exact (div_le_self (abs_nonneg _) (by exact_mod_cast G.scope_pos a)).trans
      ((h.bound a _).trans (le_abs_self D))
  have he' := (P.p z i).H_le
  rw [show Fintype.card (Spin b) = b+1 from Fintype.card_fin _,Nat.cast_succ] at he'
  unfold localValue bound
  dsimp only
  refine (abs_add_le ..).trans (add_le_add (by rw [abs_of_nonneg (Dist.H_nonneg _)]; exact he') ?_)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun a _ => he a)).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.degree i) (abs_nonneg _)

theorem root_bound (h : G.Admissible d D) (i : G.V) :
    |rootValue p ⟨G,i⟩| ≤ bound b d D := by
  unfold rootValue
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans
    ((integral_mono (G.int_local p i).norm (integrable_const _)
      (fun z => by rw [Real.norm_eq_abs]; exact G.local_bound p h i z)).trans_eq (by simp))

theorem at_root : G.value p = G.sample.avg (rootValue p) := by
  change _ = (Dist.uniform G.V).E (fun i => ∫ z, G.localValue p i z ∂labels G.V)
  rw [Dist.uniform_E,← integral_finsetSum _ (fun i _ => G.int_local p i),value,Policy.value]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  simp only [localValue,sum_add_distrib,G.net.sum_shares _ G.scope_pos,Policy.payoff,energy]

theorem trial_bound (h : G.Admissible d D) : G.value p ≤ bound b d D := by
  rw [at_root]
  exact (abs_le.mp (G.sample.law.abs_bound (f := fun i => rootValue p (G.sample.atRoot i))
    (fun i => G.root_bound p h i))).2

variable {G} {H : System b} {i : G.V} {j : H.V} {R : G.net.Node → H.net.Node → Prop}

theorem local_match (h : G.net.Iso H.net (s+2) (G.net.var i) (H.net.var j) R)
    (u : Sample G.V) (v : Sample H.V) (hu : Agree (fun a b => R (G.net.var a) (H.net.var b)) u v) :
    G.localValue p i u = H.localValue p j v := by
  have he := p.nearby h (by omega : 0+s ≤ _) (.self _) h.base.root hu
  simp only [localValue,he]
  congr 1
  refine (h.inc (by omega)).sum _ _ ?_
  intro a b hab
  rw [(h.scopes (by omega) hab.1 hab.2).card]
  apply congrArg (· / ((H.net.scope b).card:ℝ))
  apply term_match h (by omega) hab.1 hab.2
  intro x y hxy hx
  exact p.outputs h (by omega : 2+s ≤ _)
    ((Network.inc_near hab.2).trans (Network.scope_near hx)) hxy hu

theorem root_invariant : (balls b).Invariant (s+2) (rootValue p) := by
  rintro ⟨G,i⟩ ⟨H,j⟩ ⟨R,h⟩
  exact h.vars.integral _ _ (G.meas_local p i) (local_match p h)

def Vμ (μ : Law b) (p : Trial b s) := (balls b).eval μ (s+2) (rootValue p)

def pressure (μ : Law b) := ⨆ s, ⨆ p : Trial b s, Vμ μ p

variable {Gs : ℕ → System b} {μ : Law b}

theorem uniform_limit (h : ∀ j, (Gs j).Admissible d D) (ht : FiniteTables Gs)
    (hc : Locally Gs μ) (s : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ p : Trial b s, |(Gs j).value p - Vμ μ p| < ε := by
  have hh := Balls.uniform hc (finite_types h ht) (s+2) (bound b d D) he
  filter_upwards [hh] with j hj q
  rw [at_root]
  exact hj _ (root_invariant q) (fun k i => (Gs k).root_bound q (h k) i)

/-- Ordered-spin variational formula for finite table sets. -/
theorem formula (h : ∀ j, (Gs j).Admissible d D) (ht : FiniteTables Gs) (hc : Locally Gs μ) :
    Tendsto (fun j => (Gs j).P) atTop (𝓝 (pressure μ)) :=
  variational_limit (Y := Trial b) (f := fun j _ q => (Gs j).value q)
    (g := fun _ q => Vμ μ q) (uniform_limit h ht hc)
    (fun j _ q => (Gs j).upper q)
    (fun j s hs => near_rule (h j) s hs) (vanish b d D)
    (fun j _ q => (Gs j).trial_bound q (h j))

end
end Cycles.System
