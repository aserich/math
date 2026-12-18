module
public import Incidence.FactorPenalty

@[expose] public section
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section
namespace Sockets
variable {S T Q Y : Type} [Fintype S] [Fintype Q] [DecidableEq Y] {k d m n : ℕ} {a b c h t : ℝ}
  {L K U V : Rate S} {μ ν : Fin k → Trial Q} {q : Fin k → Dist Q}
  {W : Rate (Config Q k)} {P : Profile Q Y d m k}

namespace Localized
variable {w : Fin k → Fin m} {D : Fin m → Rate (Config Q k)}
theorem channel_test_shift (h : Localized w D) (hb : 1 ≤ b) (hd : ∀ i, Chan (D i) b)
    (u : Fin k → Dist Q) (j : Fin k) (v : S → Q) :
    Offset (pull (testAt (stack D) u j) v) (pull (testAt (D (w j)) u j) v)
      (edge (stack D) u - edge (D (w j)) u) := by
  rw [h.split_edge hb (fun i => hd i),h.split_test,pull_stack]
  refine Offset.rest (u := fun i => edge (D i) u) (w j) ?_ hb
    (fun i => (testAt_chan (hd i) u j).lift_map v)
  intro i hi
  rw [h.idle_input u hi]
  exact Chan.scalar (hd i) _

theorem channel_shift (h : Localized w D) (hb : 1 ≤ b) (hd : ∀ i, Chan (D i) b)
    (μ : Fin k → Trial Q) (j : Fin k) (v : S → Q) :
    Offset (pull (message (stack D) μ j) v) (pull (message (D (w j)) μ j) v)
      (H (stack D) μ - H (D (w j)) μ) := by
  have ha := stack_chan hb hd
  have hx := edge_ct ha.toRegular
  have hy := edge_ct (hd (w j)).toRegular
  rw [H,H,← (inputs_mean μ).sub hx hy]
  exact Offset.mixed (U := fun u => pull (testAt (stack D) u j) v)
    (V := fun u => pull (testAt (D (w j)) u j) v)
    (fun u => h.channel_test_shift hb hd u j v) (inputs_mean μ) ha.ge hb
    (fun u => (testAt_chan ha u j).lift_map v) (fun u => (testAt_chan (hd (w j)) u j).lift_map v)
    (pull_var (G := fun u => testAt (stack D) u j) v (testAt_var ha.toRegular j))
    (pull_var (G := fun u => testAt (D (w j)) u j) v (testAt_var (hd (w j)).toRegular j))
    (hx.sub hy)


end Localized

/-- Only likelihood bounds and the partition of the input positions matter for
regrouping. In particular these hypotheses place no finiteness restriction on outputs. -/
structure Profile.Separated (P : Profile Q Y d m k) (b : ℝ) : Prop where
  ge : 1 ≤ b
  obs : ∀ i, Chan (P.obs i) b
  fac : ∀ i, Chan (P.fac i) b
  loc : Localized P.check P.fac
  positive : ∀ i, PositiveInput (P.fac i)

namespace Profile.Separated

theorem feeds (l : Separated P b) (ht : t ∈ Set.Icc (0:ℝ) 1) (μ : Fin k → Trial Q)
    (j : Fin k) : Chan (P.received t μ j) b :=
  route_chan _ l.ge (fun i => convex_chan (message_chan (l.fac (P.check i)) μ i) ht) j

theorem raw (l : Separated P b) (ht : t ∈ Set.Icc (0:ℝ) 1) (μ : Fin k → Trial Q)
    (j : Fin k) : Chan (liftTo P.home (P.received t μ) j) b :=
  (l.feeds ht μ j).lift_map _

theorem whole (l : Separated P b) (ht : t ∈ Set.Icc (0:ℝ) 1) (μ : Fin k → Trial Q)
    (j : Fin k) : Chan (receive P.model (stage Q k t) μ j) (b^m) :=
  deliver_chan _ _ (one_le_pow₀ l.ge) (fun i =>
    convex_chan (message_chan (stack_chan l.ge l.fac) μ i) ht) j


theorem cost (l : P.Separated b) (ht : t ∈ Set.Icc (0:ℝ) 1) (μ : Fin k → Trial Q) (i : Fin k) :
    Offset (receive P.model (stage Q k t) μ i) (liftTo P.home (P.received t μ) i)
      (P.shift t μ i) := by
  let v : Config Q d → Q := fun z => z (P.home i)
  let A (j : Fin k) := pull (message (stack P.fac) μ j) v
  let R (j : Fin k) := pull (message (P.fac (P.check j)) μ j) v
  have ha (j) : Chan (A j) (b^m) := (message_chan (stack_chan l.ge l.fac) μ j).lift_map v
  have hr (j) : Chan (R j) b := (message_chan (l.fac (P.check j)) μ j).lift_map v
  have he (j) := (l.loc.channel_shift l.ge l.fac μ j v).dilute (ha j) (hr j) ht
  exact Offset.mixture he (one_le_pow₀ l.ge) l.ge (fun j => convex_chan (ha j) ht)
    (fun j => convex_chan (hr j) ht) (routes P.tag) i

theorem pricing (l : P.Separated b) (ht : t ∈ Set.Icc (0:ℝ) 1) (μ : Fin k → Trial Q) :
    F P.model (sent P.model (stage Q k t) μ) =
    (∑ i, gain (P.root t μ i) (P.prior i)) + ∑ j, P.shift t μ j := by
  have he := (Offset.series (l.cost ht μ) (one_le_pow₀ l.ge) l.ge (l.whole ht μ)
    (l.raw ht μ)).adjoin (testRow_chan l.ge (fun i => (l.obs i)))
      (stack_chan (one_le_pow₀ l.ge) (l.whole ht μ)) (stack_chan l.ge (l.raw ht μ))
  refine Eq.trans (he.pay (joint P.prior)) ?_
  exact congrArg (· + _) (sites_pay P.home l.ge (fun i => (l.obs i))
    l.ge (l.feeds ht μ) P.prior)

theorem hole_law (l : P.Separated b) (ht : t ∈ Set.Icc (0:ℝ) 1) (μ : Fin k → Trial Q) (j : Fin k) :
    report P.model.prior P.model.port
      (hole P.model.prior P.model.localObs (receive P.model (stage Q k t) μ)) j =
    P.without t μ j := by
  have he := (Offset.skip (l.cost ht μ) (one_le_pow₀ l.ge) l.ge (l.whole ht μ)
    (l.raw ht μ) j).adjoin (testRow_chan l.ge (fun i => (l.obs i)))
      (stack_chan (one_le_pow₀ l.ge) (omit_chan (one_le_pow₀ l.ge) (l.whole ht μ) j))
      (stack_chan l.ge (omit_chan l.ge (l.raw ht μ) j))
  refine Eq.trans ?_ (sites_hole P.home l.ge (fun i => (l.obs i))
    l.ge (l.feeds ht μ) P.prior j)
  exact congrArg (project (joint P.prior) (P.model.port j)) (he.law (joint P.prior))

theorem recursion (l : P.Separated b) (ht : t ∈ Set.Icc (0:ℝ) 1) (μ : Fin k → Trial Q) :
    B P.model (stage Q k t) μ = P.step t μ := by
  funext i
  apply av_ext
  intro f hf
  rw [B,cavity,transposeLaws,step,lawSum_av _ _ _ hf,lawSum_av _ _ _ hf]
  exact (routes P.tag i).eq fun j => congrArg (fun z => av z f) (l.hole_law ht μ j)

omit [DecidableEq Y] in
theorem split (l : P.Separated b) (μ : Fin k → Trial Q) :
    H (stack P.fac) μ = ∑ r, H (P.fac r) μ :=
  l.loc.split_H l.ge (fun i => (l.fac i)) μ

theorem objective (l : P.Separated b) (ht : t ∈ Set.Icc (0:ℝ) 1) (μ : Fin k → Trial Q) :
    J P.model (stage Q k t) μ = P.worth t μ := by
  rw [J,l.pricing ht,Good.total,worth]
  change _ - ((k:ℝ)-1)*t*H (stack P.fac) μ = _
  rw [l.split]
  ring



theorem sound (l : P.Separated b) : Sound P.model (max (b^d) (b^m)) :=
  ⟨(testRow_chan l.ge l.obs).grow (le_max_left _ _),
    (stack_chan l.ge l.fac).grow (le_max_right _ _),routes_sym _⟩

theorem bary (l : P.Separated b) (ht : t ∈ Set.Icc (0:ℝ) 1) (hm : P.step t μ = μ)
    (i : Fin k) : Bary (P.priorAt i) (μ i) := by
  have hh := l.sound.B_bary (stage_allowed Q k l.sound.ge ht) μ i
  rwa [P.prior_eq,l.recursion ht,hm] at hh

theorem root_cost (l : P.Separated b) (ht : t ∈ Set.Icc (0:ℝ) 1) (μ : Fin k → Trial Q) :
    (∑ i, known (P.prior i) (P.root t μ i)) =
      (∑ i, known (P.prior i) (P.obs i)) +
      t * ∑ j, known (P.priorAt j) (message (P.fac (P.check j)) μ j) := by
  rw [← P.received_cost t μ]
  exact consumed P.home P.prior (fun i => (l.obs i)) l.ge (l.feeds ht μ)

theorem root_entropy (l : P.Separated b) (ht : t ∈ Set.Icc (0:ℝ) 1) (μ : Fin k → Trial Q) :
    (∑ i, remaining (P.prior i) (P.root t μ i)) = (∑ i, entropy (P.prior i)) -
      ((∑ i, known (P.prior i) (P.obs i)) +
       t * ∑ j, known (P.priorAt j) (message (P.fac (P.check j)) μ j)) +
      ∑ i, gain (P.root t μ i) (P.prior i) := by
  have hc (i) : Chan (P.root t μ i) (b*b^k) :=
    site_chan _ (fun i => (l.obs i)) l.ge (l.feeds ht μ) i
  simp only [fun i => (hc i).site_entropy,sum_add_distrib,sum_sub_distrib,l.root_cost ht]

theorem entropy_value (l : P.Separated b) (ht : t ∈ Set.Icc (0:ℝ) 1) (hq : ∀ i, Bary (P.priorAt i) (μ i)) :
    P.uncertainty t μ = P.offset t + P.value t μ := by
  rw [uncertainty,l.root_entropy ht,l.loc.regular_charge l.fac l.positive hq,offset,
    priorEntropy,value,worth]
  ring


theorem local_price (l : P.Separated b) :
    known P.model.prior P.model.localObs = ∑ i, known (P.prior i) (P.obs i) := by
  let k (i : Fin d) : Rate (Config Q d) := pull (P.obs i) (fun z => z i)
  have hc (i) : Chan (k i) b := (l.obs i).lift_map _
  refine (known_stack l.ge hc (joint P.prior)).trans ?_
  exact sum_congr rfl fun i _ =>
    joint_one P.prior i (fun x => P.obs i (fun w => phi (w x)))

theorem price (l : P.Separated b) :
    (entropy P.model.prior - (known P.model.prior P.model.localObs +
      known (joint (slotPrior P.model)) P.model.factor))/d = P.offset 1 := by
  rw [P.prior_eq,l.local_price,
    show known (joint P.priorAt) P.model.factor = _ from known_stack l.ge l.fac (joint P.priorAt),
    show entropy P.model.prior = ∑ i, entropy (P.prior i) from entropy_joint _,
    offset,priorEntropy,one_mul,sub_div]

theorem fixed_iff (l : P.Separated b) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    B P.model (stage Q k t) μ = μ ↔ P.step t μ = μ := by rw [l.recursion ht]

theorem separated_maximum (l : P.Separated b) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hx : Maximum P.model (stage Q k t) c) :
    IsGreatest {z | ∃ μ, P.step t μ = μ ∧ P.uncertainty t μ = z} (P.offset t + c/d) := by
  obtain ⟨μ,hμ,hj,hm⟩ := hx
  have he := (l.fixed_iff ht).mp hμ
  refine ⟨⟨μ,he,?_⟩,?_⟩
  · rw [l.entropy_value ht (l.bary ht he),value,← l.objective ht,hj]
  rintro _ ⟨ν,hν,rfl⟩
  rw [l.entropy_value ht (l.bary ht hν),value,← l.objective ht]
  exact add_le_add_right (div_le_div_of_nonneg_right
    (hm _ ((l.fixed_iff ht).mpr hν)) (Nat.cast_nonneg _)) _
end Profile.Separated
end Sockets
