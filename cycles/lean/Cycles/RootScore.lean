module
public import Cycles.Incidence
public import Cycles.FKFinite

@[expose] public section
namespace Cycles.Graph
noncomputable section
open MeasureTheory Filter Real Finset
open scoped Classical

variable (G : Graph) (q w : ℝ) {s : ℕ} (p : EdgeRule s)

def score (v : G.V) (K : ℕ) (z : Sample G.E) :=
  let P := p.use G.net
  (1:ℝ)/2 * (∑ e ∈ G.star v, P.edgeTerm w z e) +
    log q * G.reciprocal (P.chosen z) v K

def rootScore (q w : ℝ) (p : EdgeRule s) (K : ℕ) (x : Root) :=
  ∫ z, x.graph.score q w p x.root K z ∂labels x.graph.E

def rootBound (q w : ℝ) (d : ℕ) := (d:ℝ) / 2 * (2 + |log w|) + |log q|

theorem meas_score (v : G.V) (K : ℕ) : Measurable (G.score q w p v K) := by
  let P := p.use G.net
  have he (i : G.E) : Measurable (fun z => P.edgeTerm w z i) := by
    simp only [Policy.edgeTerm,Policy.prob,bool_entropy]
    exact (Dist.meas_entropy (P.meas i)).add ((P.meas i true).mul measurable_const)
  exact (measurable_const.mul (Finset.measurable_sum _ fun i _ => he i)).add
    (measurable_const.mul (P.code.meas (fun y => G.reciprocal (active y) v K)))

theorem score_int (v : G.V) (K : ℕ) : Integrable (G.score q w p v K) (labels G.E) := by
  let P := p.use G.net
  exact ((integrable_finsetSum _ fun i _ => P.int_edge w i).const_mul _).add
    ((P.code.integrable _ (fun y => G.reciprocal (active y) v K)).const_mul _)

theorem score_bound {d : ℕ} (hd : G.bounded d) (v : G.V) (K : ℕ) (z : Sample G.E) :
    |G.score q w p v K z| ≤ rootBound q w d := by
  let P := p.use G.net
  have he (e : G.E) : |P.edgeTerm w z e| ≤ 2 + |log w| := by
    rw [Policy.edgeTerm,Policy.prob,bool_entropy]
    apply (abs_add_le ..).trans
    rw [abs_of_nonneg (P.p z e).H_nonneg,abs_mul,abs_of_nonneg ((P.p z e).nn true)]
    have h1 := (P.p z e).H_le
    rw [Fintype.card_bool,Nat.cast_ofNat] at h1
    exact add_le_add h1 (mul_le_of_le_one_left (abs_nonneg _) ((P.p z e).le _))
  have hs : |∑ e ∈ G.star v, P.edgeTerm w z e| ≤ (d:ℝ)*(2+|log w|) :=
    (abs_sum_le_sum_abs _ _).trans <| (sum_le_sum (fun i _ => he i)).trans <| by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd v) (by positivity)
  have hr := G.reciprocal_bound (P.chosen z) v K
  unfold score rootBound
  dsimp only
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),abs_of_nonneg hr.1]
  exact add_le_add (by linarith only [hs]) (mul_le_of_le_one_right (abs_nonneg _) hr.2)

theorem root_bound {d : ℕ} (hd : G.bounded d) (v : G.V) (K : ℕ) :
    |rootScore q w p K ⟨G,v⟩| ≤ rootBound q w d := by
  unfold rootScore
  simp only [← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans
    ((integral_mono (G.score_int q w p v K).norm (integrable_const _)
      (fun z => by rw [Real.norm_eq_abs]; exact G.score_bound q w p hd v K z)).trans_eq (by simp))

theorem root_sum (K : ℕ) (z : Sample G.E) :
    ∑ v, G.score q w p v K z =
    (∑ e, (p.use G.net).edgeTerm w z e) +
      log q * ∑ v, G.reciprocal ((p.use G.net).chosen z) v K := by
  simp only [score,sum_add_distrib,← Finset.mul_sum,handshake]
  ring

theorem root_error (K : ℕ) (hk : 0 < K) :
    |G.ruleValue q w p - G.sample.avg (rootScore q w p K)| ≤ |log q| / K := by
  let P := p.use G.net
  let v := fun z => (∑ e, P.edgeTerm w z e) + log q * (G.k (P.chosen z):ℝ)
  let f := fun z => ∑ i, G.score q w p i K z
  have hv : Integrable v (labels G.E) :=
    (integrable_finsetSum _ (fun i _ => P.int_edge w i)).add
      ((P.code.integrable _ (fun y => (G.k (active y):ℝ))).const_mul _)
  have hf : Integrable f (labels G.E) :=
    integrable_finsetSum _ (fun i _ => G.score_int q w p i K)
  have hb (z : Sample G.E) : ‖v z - f z‖ ≤ |log q| * (G.n * (1/K)) := by
    have h (i : G.V) := G.reciprocal_err (P.chosen z) i K hk
    unfold v f
    rw [Real.norm_eq_abs,root_sum,add_sub_add_left_eq_sub,← mul_sub,abs_mul,k_root,← sum_sub_distrib]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [abs_of_nonneg (sum_nonneg (fun i _ => (h i).1))]
    exact (sum_le_sum (fun i _ => (h i).2)).trans_eq (by rw [sum_const,card_univ,nsmul_eq_mul])
  have he : G.sample.avg (rootScore q w p K) = (∫ z, f z ∂labels G.E) / G.n := by
    change (Dist.uniform G.V).E (fun i => ∫ z, G.score q w p i K z ∂labels G.E) = _
    rw [Dist.uniform_E,← integral_finsetSum _ (fun i _ => G.score_int q w p i K)]
  rw [he]
  change |(∫ z, v z ∂labels G.E) / G.n - _| ≤ _
  rw [← sub_div,← integral_sub hv hf,abs_div,abs_of_pos G.n_pos,← Real.norm_eq_abs]
  refine (div_le_div_of_nonneg_right ((norm_integral_le_integral_norm _).trans
    (integral_mono (hv.sub hf).norm (integrable_const _) hb)) G.n_pos.le).trans_eq ?_
  have hn := G.n_pos
  simp only [integral_const,probReal_univ,one_smul]
  field_simp

variable {G} {H : Graph} {r : ℕ} {v : G.V} {v' : H.V} {R : G.net.Node → H.net.Node → Prop}

theorem star_match (h : G.net.Iso H.net r (G.vertex v) (H.vertex v') R) (hr : 1 ≤ r) :
    Match (G.star v) (H.star v') (fun e f => R (G.edge e) (H.edge f) ∧ e ∈ G.star v) :=
  h.vars.restrict
    (fun _ he => Network.mem_ball.mpr (((star_iff.mp he).near.symm G.net.adj_symm).mono hr))
    (fun _ he => Network.mem_ball.mpr (((star_iff.mp he).near.symm H.net.adj_symm).mono hr))
    (fun he => star_iff.trans ((endpoints h he h.base.root).trans star_iff.symm))

def radius (s K : ℕ) := 2*K + 2*s + 2

theorem score_match (K : ℕ) (h : G.net.Iso H.net (radius s K) (G.vertex v) (H.vertex v') R)
    (u : Sample G.E) (u' : Sample H.E) (hu : Agree (fun a b => R (G.edge a) (H.edge b)) u u') :
    G.score q w p v K u = H.score q w p v' K u' := by
  have hr : 1 ≤ radius s K := by unfold radius; omega
  have he := (star_match h hr).sum ((p.use G.net).edgeTerm w u) ((p.use H.net).edgeTerm w u')
    (by
      intro i j hij
      have hn := (star_iff.mp hij.2).near.symm G.net.adj_symm
      have h' := p.nearby h (by unfold radius; omega : 1+(2*s+1) ≤ _) hn hij.1 hu
      unfold Policy.edgeTerm Policy.prob
      rw [h'])
  have hr' : 0+2*K ≤ radius s K := by unfold radius; omega
  have h' := h.sub h.base.root (.self 0) hr'
  have ha : Aligned (fun i j => R i j ∧ Near G.net.adj (G.vertex v) (2*K) i)
      ((p.use G.net).chosen u) ((p.use H.net).chosen u') := by
    intro i j hij
    have hh := p.outputs h (by unfold radius; omega : 2*K+(2*s+1) ≤ _) hij.2 hij.1 hu
    simp only [Policy.chosen,mem_active,hh]
  have hc := layer_card h' ha h'.base.root (.self 0) (by omega : 0+2*K ≤ 2*K)
  simp only [score,he,reciprocal,hc]

theorem invariant (K : ℕ) : balls.Invariant (radius s K) (rootScore q w p K) := by
  rintro ⟨G,v⟩ ⟨H,v'⟩ ⟨R,h⟩
  obtain ⟨Q,h'⟩ := incidence (G := G) (H := H) (v := v) (w := v') h
  exact h'.vars.integral _ _ (G.meas_score q w p v K) (score_match q w p K h')

end
end Cycles.Graph
