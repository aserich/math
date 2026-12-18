module
public import Cycles.ScalarExtension

@[expose] public section
namespace Cycles.OrderRule
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical


variable {s : ℕ} (p : OrderRule s) (G : Graph) (q w : ℝ)

/-- The literal threshold set U ≤ p, with labels on their unit intervals. -/
def selected (z : Uniforms G.E) := univ.filter (fun i => z.2 i ≤ p.read G z i)

def value :=
  (∫ z, (∑ e, (binaryEntropy (p.read G (clamp z) e).val + (p.read G (clamp z) e).val * log w)) +
    log q * (G.k (p.selected G (clamp z)):ℝ) ∂labels G.E) / G.n

def optimum (s : ℕ) := ⨆ p : OrderRule s, p.value G q w

theorem finite_value : p.value G q w = G.ruleValue q w p.extend := by
  rw [value,Graph.ruleValue,Graph.trial]
  congr 1
  apply integral_congr_ae
  filter_upwards [val_clamp (E:=G.E)] with z hz
  have he : p.selected G (clamp z) = (p.extend.use G.net).chosen z := by
    rw [selected,Policy.chosen_eq]
    apply filter_congr
    intro e _
    change (val (clamp z)).2 e ≤ (p.read G (clamp z) e).val ↔ _
    rw [hz, p.extend_prob]
  simp only [he,Policy.edgeTerm,p.extend_prob G z]

theorem restricted_value (a : EdgeRule s) :
    (restrict a).value G q w = G.ruleValue q w a := by
  rw [value,Graph.ruleValue,Graph.trial]
  congr 1
  apply integral_congr_ae
  filter_upwards [val_clamp (E:=G.E)] with z hz
  have he : (restrict a).selected G (clamp z) = (a.use G.net).chosen z := by
    rw [selected,Policy.chosen_eq]
    apply filter_congr
    intro e _
    change (val (clamp z)).2 e ≤ (a.use G.net).prob (val (clamp z)) e ↔ _
    rw [hz]
  rw [he]
  simp only [Policy.edgeTerm,restrict,hz]

theorem finite_supremum (s : ℕ) : optimum G q w s = G.V_s q w s := by
  apply congrArg sSup
  ext y
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨p.extend,(p.finite_value G q w).symm⟩
  · rintro ⟨a,rfl⟩
    exact ⟨restrict a,restricted_value G q w a⟩

theorem finite {q w : ℝ} (hq : 1 < q) (hw : 0 < w) {d : ℕ} (hd : G.bounded d)
    (s : ℕ) (hs : 1 ≤ s) :
    0 ≤ G.P q w - optimum G q w s ∧
      G.P q w - optimum G q w s ≤ Graph.constant q w d / log (2 + (s:ℝ)) := by
  rw [finite_supremum]
  exact G.finite hq hw hd s hs

variable {Ω : Type*} [MeasurableSpace Ω] (L : Indexed.Law Ω) {A : ℕ → Graph}

def V := L.V q w p.extend

theorem prob_at_edge {T : Indexed} {e : Indexed.Link} (z : Sample Indexed.Link) (h : T.valid e) :
    T.probability p.extend z e =
      (p.read (T.cut e.1 (2*s+2)) (clamp (T.restrict e.1 (2*s+2) z)) (Indexed.window s h)).val := by
  rw [Indexed.probability,dite_eq_left h,p.extend_prob]

variable {L}

theorem rule_limit (h : L.approximates A) :
    Tendsto (fun j => p.value (A j) q w) atTop (𝓝 (p.V q w L)) := by
  simp only [finite_value]
  exact Indexed.Law.rule_limit h q w p.extend

theorem limiting_supremum (h : L.approximates A) (s : ℕ) :
    (⨆ p : OrderRule s, p.V q w L) = ⨆ a : EdgeRule s, L.V q w a := by
  apply congrArg sSup
  ext y
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨p.extend,rfl⟩
  · rintro ⟨a,rfl⟩
    refine ⟨restrict a,?_⟩
    have hh := (restrict a).rule_limit q w h
    simp only [restricted_value] at hh
    exact tendsto_nhds_unique hh (Indexed.Law.rule_limit h q w a)

/-- The limiting formula over scalar rules defined only on actual graph
edge balls and only on the unit cube. -/
theorem formula {q w : ℝ} (h : L.approximates A) (hq : 1 < q) (hw : 0 < w) :
    Tendsto (fun j => (A j).P q w) atTop (𝓝 (⨆ s, ⨆ p : OrderRule s, p.V q w L)) := by
  simp only [limiting_supremum q w h]
  exact Indexed.Law.formula h hq hw

set_option maxHeartbeats 900000 in
theorem finite_power {q w : ℝ} (hq : 1 < q) (hw : 0 < w)
    {d : ℕ} (hd : G.bounded d) (s : ℕ) (hs : 1 ≤ s) :
    0 ≤ G.P q w - optimum G q w s ∧
    G.P q w - optimum G q w s ≤
      (√(3/2) * d * (1 + Graph.costBound q w ^ 2) + 2 * log q) /
        (s:ℝ) ^ (1/3:ℝ) := by
  let t := (s:ℝ) ^ (1/3:ℝ)
  have ht : 1 ≤ t := Real.one_le_rpow (by exact_mod_cast hs) (by norm_num)
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have ht3 : t^3 = (s:ℝ) := by
    unfold t
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  let K := ⌊t⌋₊
  let j := ⌊2*t^2/3⌋₊
  have hk : 1 ≤ K := Nat.le_floor (by simpa using ht)
  have hk1 : (1:ℝ) ≤ K := by exact_mod_cast hk
  have hk0 : (0:ℝ) < K := zero_lt_one.trans_le hk1
  have hkt : (K:ℝ) ≤ t := Nat.floor_le ht0.le
  have htk : t ≤ 2*(K:ℝ) := by linarith [show t < (K:ℝ)+1 from Nat.lt_floor_add_one t]
  have hj : (j:ℝ) ≤ 2*t^2/3 := Nat.floor_le (by positivity)
  have hm : 2*t^2/3 < ((j+1:ℕ):ℝ) := by
    push_cast
    exact Nat.lt_floor_add_one _
  have hfit : (2*K+1)*(j+1-1) ≤ 2*s+1 := by
    have hr : (2*(K:ℝ)+1)*j ≤ 2*(s:ℝ)+1 := calc
      _ ≤ (3*t)*(2*t^2/3) := mul_le_mul (by linarith) hj (by positivity) (by positivity)
      _ = 2*(s:ℝ) := by rw [← ht3]; ring
      _ ≤ _ := by linarith
    rw [Nat.add_sub_cancel]
    exact_mod_cast hr
  have htM : t ≤ √(3/2) * √((j+1:ℕ):ℝ) := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact (Real.le_sqrt ht0.le (by positivity)).mpr (by linarith)
  obtain ⟨L,hc,he⟩ := G.approximate_scan hq hw hk s (j+1) (by omega) hfit
  let P := L.lift G.net.frame (2*s+1) hc
  have hp : P.Local G.net.frame (2*s+1) := L.lift_local _ _ hc
  let a : EdgeRule s := Rule.extend (G := G.net) P hp
  have hu := G.V_le hq hw (s := s)
  have hb : BddAbove (Set.range (fun p : EdgeRule s => G.ruleValue q w p)) :=
    ⟨_,Set.forall_mem_range.mpr hu⟩
  rw [finite_supremum]
  refine ⟨sub_nonneg.mpr (ciSup_le hu),?_⟩
  have ha : G.ruleValue q w a ≤ G.V_s q w s := le_ciSup hb a
  unfold a at ha
  rw [Graph.ruleValue,Graph.trial_eq,Rule.extend_value,
    show P.value (G.energy q w) = _ from L.lift_value _ _ hc _] at ha
  have hn := G.n_pos
  have hq0 := log_pos hq
  have h1 : 1 / √((j+1:ℕ):ℝ) ≤ √(3/2) / t := by
    rw [div_le_div_iff₀ (by positivity) ht0,one_mul]
    exact htM
  have h2 : 1 / (K:ℝ) ≤ 2 / t := by
    rw [div_le_div_iff₀ hk0 ht0,one_mul]
    exact htk
  let c := 1 + Graph.costBound q w ^ 2
  have hc0 : 0 ≤ c := by unfold c; positivity
  rw [add_assoc] at he
  have he' := div_le_div_of_nonneg_right he hn.le
  rw [add_div] at he'
  refine sub_le_iff_le_add'.mpr (he'.trans (add_le_add ha ?_))
  calc
    _ = ((2*G.m*c)*(1 / √((j+1:ℕ):ℝ)) + G.n*log q*(1 / (K:ℝ))) / G.n := by
      unfold c
      ring
    _ ≤ ((d*G.n*c)*(√(3/2) / t) + G.n*log q*(2 / t)) / G.n := by
      apply div_le_div_of_nonneg_right _ hn.le
      exact add_le_add (mul_le_mul (mul_le_mul_of_nonneg_right (G.edges_bound hd) hc0)
        h1 (by positivity) (by positivity)) (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ = _ := by
      change _ = (√(3/2) * d * c + 2 * log q) / t
      field_simp

end
end Cycles.OrderRule
