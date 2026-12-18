import BernMerge
open Selection Real Finset Filter Topology
noncomputable section
namespace Sparse.Edges
variable {Q : Type} [Fintype Q] (p : Selection.Dist Q) (A : Q → Q → ℝ)

/-- The edge probability in this finite product is A(x_i,x_j)/n.
    Only sufficiently large n are used, so this is in [0,1]. -/
def simpleEntropy (n : ℕ) :=
  bern (iid p n) (iid p n) (fun i : Pair n => (n:ℝ)⁻¹ • edge A i)

def simpleInfo (n : ℕ) := entropy (iid p n) - simpleEntropy p A n

theorem bridge_bound {S J Y : Type} [Fintype S] [Fintype J] [DecidableEq J] [Fintype Y]
    (q : Selection.Dist S) (v : Y → ℝ) (f : J → S → Y) {b a ε : ℝ} (hb : 1 ≤ b)
    (hv : v ∈ box Y 0 b) (ha : 0 ≤ a) (hab : a*b < 1)
    (h : ∀ r : Selection.Dist Y, cost r (a • point v) ≤ a * (phi (r.E v) + ε)) :
    |av (update q (∑ i, a • point (v ∘ f i))) entropy -
      bern q q (fun i => a • (v ∘ f i))| ≤ Fintype.card J * (a*ε + (a*b)^2) := by
  refine hybrid_all q hb (fun i => a • point (v ∘ f i)) (fun i => a • (v ∘ f i))
    (fun i => (Valid.point hb (v:=v ∘ f i) (fun x => hv _)).scale ha)
    (fun i x => mul_nonneg ha (hv _).1)
    (fun i x => sub_nonneg.mpr ((mul_le_mul_of_nonneg_left (hv (f i x)).2 ha).trans hab.le))
    (fun i r => local_step r (f i) hb hv ha hab h)

theorem edge_estimate {n : ℕ} {b ε : ℝ} (hb : 1 ≤ b) (hv : ∀ i j, A i j ∈ Set.Icc (0:ℝ) b)
    (he : 0 < ε) (ha : 0 ≤ (n:ℝ)⁻¹) (hab : (n:ℝ)⁻¹*b < 1)
    (h : ∀ q : Selection.Dist (Q × Q), cost q ((n:ℝ)⁻¹ • point (fun z => A z.1 z.2)) ≤
      (n:ℝ)⁻¹ * (phi (q.E (fun z => A z.1 z.2)) + ε)) :
    |av (update (iid p n) (off A n)) entropy - simpleEntropy p A n| ≤
      (n:ℝ)^2 * ((n:ℝ)⁻¹ * ε + ((n:ℝ)⁻¹ * b)^2) := by
  have hcj : (Fintype.card (Pair n):ℝ) ≤ (n:ℝ)^2 := by
    have := Fintype.card_subtype_le (fun z : Fin n × Fin n => z.1 < z.2)
    simpa [Fintype.card_prod,sq] using (Nat.cast_le (α:=ℝ)).mpr this
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hcj (by positivity))
  unfold off simpleEntropy edge
  exact bridge_bound (iid p n) (fun z : Q × Q => A z.1 z.2)
    (fun i : Pair n => fun z => (z i.val.1,z i.val.2)) hb (fun _ => hv _ _) ha hab h

omit [Fintype Q] in
theorem loop_mass (n : ℕ) (hn0 : 0 < (n:ℝ)) : mass (loops A n) = 1/2 := by
  simp [mass,loops,point]
  field_simp

theorem finite_comparison (hs : ∀ i j, A i j = A j i)
    {b C ε : ℝ} (hb : 1 ≤ b) (hv : ∀ i j, A i j ∈ Set.Icc (0:ℝ) b)
    (hc : ∀ x ∈ Set.Icc (0:ℝ) b, |phi x| ≤ C) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      |graphEntropy p (table A) (1/2) n - simpleEntropy p A n / n| ≤ ε + (C+b^2)/n := by
  have hh : (fun z : Q × Q => A z.1 z.2) ∈ box _ 0 b := fun z => hv _ _
  filter_upwards [uniform_gain hb hh he, tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop b),eventually_gt_atTop 0] with n h hn hn'
  have hn0 : 0 < (n:ℝ) := by positivity
  have ha := (inv_pos.mpr hn0).le
  have hab : (n:ℝ)⁻¹*b < 1 := by rw [inv_mul_lt_iff₀ hn0,mul_one]; exact hn
  have hv' (i : Pair n) : edge A i ∈ box _ 0 b := fun _ => hv _ _
  have hl (i : Pair n) := (Valid.point hb (hv' i)).scale ha
  have hlo : Valid (off A n) b := valid_sum _ hb fun i _ => hl i
  have hk : Valid (loops A n) b :=
    valid_sum (G := fun i : Fin n => ((n:ℝ)⁻¹/2) • point (fun z : Config Q n => A (z i) (z i))) _ hb fun i _ => (Valid.point hb (v:=fun z : Config Q n => A (z i) (z i)) (fun z => hv (z i) (z i))).scale (by positivity)
  have hc' := loop_cost (iid p n) hlo hk hc
  rw [loop_mass A n hn0] at hc'
  have hh' := edge_estimate p A hb hv he ha hab h
  rw [graphEntropy,merge A hs,← sub_div,abs_div,abs_of_pos hn0,div_le_iff₀ hn0]
  have bd := (abs_sub_le _ (av (update (iid p n) (off A n)) entropy) _).trans
    (add_le_add hc' hh')
  refine le_trans bd ?_
  field_simp
  apply le_of_eq
  ring

theorem entropy_transfer (hs : ∀ i j, A i j = A j i) (ha : ∀ i j, 0 ≤ A i j) :
    Tendsto (fun n : ℕ => Statement.conditional p (table A) (1/2) n - simpleEntropy p A n / n)
      atTop (𝓝 0) := by
  obtain ⟨b,hb,hv⟩ := finite_cap (k:=1) (fun x : Fin 1 → Q × Q => A (x 0).1 (x 0).2)
    (fun _ => ha _ _)
  have hv' (i j) : A i j ∈ Set.Icc (0:ℝ) b := hv (fun _ => (i,j))
  obtain ⟨C,hc⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=b)).exists_bound_of_continuousOn phi_ct.continuousOn
  simp only [Real.norm_eq_abs] at hc
  rw [Metric.tendsto_nhds]
  intro ε he
  have h0 : Tendsto (fun n : ℕ => (C+b^2)/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [finite_comparison p A hs hb hv' hc (half_pos he),
    h0.eventually (gt_mem_nhds (half_pos he)),eventually_gt_atTop 0] with n hn hlt hpos
  let : NeZero n := ⟨hpos.ne'⟩
  rw [Real.dist_eq,sub_zero,Statement.conditional_eq p (W:=table A) (t:=1/2) (fun _ => ha _ _) (by norm_num)]
  exact hn.trans_lt (by linarith)

theorem bernoulli_sbm (hs : ∀ i j, A i j = A j i) (ha : ∀ i j, 0 ≤ A i j) :
    ∃ μ, Statement.fixed p (table A) (1/2) μ ∧
      (∀ ν, Statement.fixed p (table A) (1/2) ν →
        Statement.uncertainty (table A) (1/2) ν ≤ Statement.uncertainty (table A) (1/2) μ) ∧
      Tendsto (fun n : ℕ => simpleInfo p A n / n) atTop
        (𝓝 (entropy p - Statement.uncertainty (table A) (1/2) μ)) := by
  obtain ⟨μ,hf,hm,hl⟩ := Statement.conditional_selection p (table A) (1/2) (fun z => ha _ _) (by norm_num)
  have h := hl.sub (entropy_transfer p A hs ha)
  rw [sub_zero] at h
  refine ⟨μ,hf,hm,(tendsto_const_nhds.sub h).congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hi : entropy (iid p n) = n * entropy p := by
    simpa using! entropy_joint (fun _ : Fin n => p)
  rw [simpleInfo,sub_div,hi,mul_div_cancel_left₀ _ (by positivity),sub_sub_cancel]
end Sparse.Edges
