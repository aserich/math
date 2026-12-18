module
public import Cycles.RootScore
public import Cycles.Limit

@[expose] public section
namespace Cycles.Graph
noncomputable section
open MeasureTheory Real Filter Topology
open scoped Classical

/-- Expected contribution at the uniform root, with reciprocal cluster size
set to zero above K. Specifying the law by ball probabilities also covers
infinite components, on which every such truncation is zero. -/
def truncation (μ : Law) (q w : ℝ) {s : ℕ} (K : ℕ) (p : EdgeRule s) :=
  balls.eval μ (radius s K) (rootScore q w p K)

def Vμ (μ : Law) (q w : ℝ) {s : ℕ} (p : EdgeRule s) := atLimit (truncation μ q w) p

def pressure (μ : Law) (q w : ℝ) :=
  if w = 0 then log q else ⨆ s, ⨆ p : EdgeRule s, Vμ μ q w p

variable {G H : ℕ → Graph} {μ : Law} {d s : ℕ} {q w : ℝ}

theorem tracks (h : Locally G μ) (hd : ∀ j, (G j).bounded d) (q w : ℝ) (s : ℕ) :
    Tracks (fun j p => (G j).ruleValue q w p) (truncation μ q w (s := s)) := by
  intro ε he
  have he' := half_pos he
  have ht : Tendsto (fun K : ℕ => |log q| / (K:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (gt_mem_nhds he'),eventually_ge_atTop 1] with K hK hk
  have hu := Balls.uniform h (finite_types hd) (radius s K) (rootBound q w d) he'
  filter_upwards [hu] with j hj p
  have h1 := hj _ (invariant q w p K) (fun l v => (G l).root_bound q w p (hd l) v K)
  have h2 := (G j).root_error q w p K hk
  exact (abs_sub_le _ ((G j).sample.avg (rootScore q w p K)) _).trans_lt
    ((add_lt_add (h2.trans_lt hK) h1).trans_eq (add_halves _))

theorem truncation_limit (h : Sofic G μ) (q w : ℝ) (p : EdgeRule s) :
    Tendsto (fun K => truncation μ q w K p) atTop (𝓝 (Vμ μ q w p)) := by
  obtain ⟨d,hd⟩ := h.2
  exact (tracks h.1 hd q w s).tends p

theorem rule_limit (h : Sofic G μ) (q w : ℝ) (p : EdgeRule s) :
    Tendsto (fun j => (G j).ruleValue q w p) atTop (𝓝 (Vμ μ q w p)) := by
  obtain ⟨d,hd⟩ := h.2
  exact (tracks h.1 hd q w s).limit p

theorem rule_bound (A : Graph) (ha : A.bounded d) (q w : ℝ) (p : EdgeRule s) :
    A.ruleValue q w p ≤ rootBound q w d + |log q| := by
  have ht := A.root_error q w p 1 (by decide)
  rw [Nat.cast_one,div_one] at ht
  have hb : |A.sample.avg (rootScore q w p 1)| ≤ rootBound q w d :=
    A.sample.law.abs_bound (fun i => A.root_bound q w p ha i 1)
  linarith only [(abs_le.mp hb).2,(abs_le.mp ht).2]

theorem vanish (q w : ℝ) (d : ℕ) :
    Tendsto (fun s : ℕ => constant q w d / log (2+(s:ℝ))) atTop (𝓝 0) := by
  apply tendsto_const_nhds.div_atTop
  exact tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)

/-- The limiting variational formula in Theorem 2. -/
theorem formula (h : Locally G μ) (hd : ∀ j, (G j).bounded d) (hq : 1 < q) (hw : 0 < w) :
    Tendsto (fun j => (G j).P q w) atTop (𝓝 (⨆ s, ⨆ p : EdgeRule s, Vμ μ q w p)) :=
  variational_limit (Y := EdgeRule) (f := fun j _ p => (G j).ruleValue q w p)
    (g := fun _ p => Vμ μ q w p) (fun s _ he => (tracks h hd q w s).uniform he)
    (fun j _ p => (G j).V_le hq hw p)
    (fun j s hs => (G j).near_rule hq hw (hd j) s hs) (vanish q w d)
    (fun j _ p => rule_bound (G j) (hd j) q w p)

/-- Theorem 1. The only inputs from the sequence are convergence of the
usual rooted-ball probabilities and a uniform degree bound. -/
theorem locality (h : Locally G μ) (hd : ∀ j, (G j).bounded d) (hq : 1 < q) (hw : 0 ≤ w) :
    Tendsto (fun j => (G j).P q w) atTop (𝓝 (pressure μ q w)) := by
  rcases hw.eq_or_lt with e|hw
  · subst w
    simp only [P_zero,pressure,ite_true]
    exact tendsto_const_nhds
  rw [pressure,ite_eq_right hw.ne']
  exact formula h hd hq hw

theorem converges (hd : ∀ j, (G j).bounded d)
    (h : ∀ r t, ∃ a, Tendsto (fun j => balls.freq (G j).sample r t) atTop (𝓝 a))
    (hq : 1 < q) (hw : 0 ≤ w) : ∃ a, Tendsto (fun j => (G j).P q w) atTop (𝓝 a) := by
  obtain ⟨μ,hμ⟩ := of_frequencies h
  exact ⟨_,locality hμ hd hq hw⟩

theorem Sofic.limit (h : Sofic G μ) (hq : 1 < q) (hw : 0 ≤ w) :
    Tendsto (fun j => (G j).P q w) atTop (𝓝 (pressure μ q w)) := by
  obtain ⟨d,hd⟩ := h.2
  exact locality h.1 hd hq hw

/-- Corollary 3. The two bounds on the degrees can be different. -/
theorem independent (hg : Sofic G μ) (hh : Sofic H μ) (hq : 1 < q) (hw : 0 ≤ w) :
    Tendsto (fun j => (G j).P q w) atTop (𝓝 (pressure μ q w)) ∧
    Tendsto (fun j => (H j).P q w) atTop (𝓝 (pressure μ q w)) :=
  ⟨hg.limit hq hw,hh.limit hq hw⟩

def logActivity (μ : Law) (q t : ℝ) := pressure μ q (exp t)

theorem log_limit (h : Sofic G μ) (hq : 1 < q) (t : ℝ) :
    Tendsto (fun j => (G j).P q (exp t)) atTop (𝓝 (logActivity μ q t)) :=
  h.limit hq (exp_pos t).le

/-- Corollary 4, including convergence in probability for growing graphs. -/
theorem edge_density (h : Sofic G μ) (hq : 1 < q) :
    ConvexOn ℝ Set.univ (logActivity μ q) ∧
    ∀ t v, HasDerivAt (logActivity μ q) v t →
      Tendsto (fun j => (G j).density q (exp t)) atTop (𝓝 v) ∧
      (Tendsto (fun j => (G j).n) atTop atTop → ∀ ε > 0,
        Tendsto (fun j => (G j).deviation q (exp t) v ε) atTop (𝓝 0)) :=
  ⟨convex_pressure hq (log_limit h hq),fun _ _ hd =>
    ⟨mean_density hq (log_limit h hq) hd,fun hn _ hε =>
      density_concentration hq (log_limit h hq) hd hn hε⟩⟩

end
end Cycles.Graph
