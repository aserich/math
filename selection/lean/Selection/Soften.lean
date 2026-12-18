module
public import Selection.Tangent

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S : Type} {u v : S → ℝ} {L K : Rate S} {a b c : ℝ} {f g : (S → ℝ) → ℝ}

/-- Contract a likelihood towards the constant one. At any positive
    contraction the result is uniformly positive on the whole orthant. -/
def soft (s x : ℝ) := (1-s) * x + s
def blur (s : ℝ) (v : S → ℝ) : S → ℝ := fun i => soft s (v i)

theorem blur_ct (s : ℝ) : Continuous (blur (S := S) s) :=
  continuous_pi fun i => (continuous_const.mul (continuous_apply i)).add continuous_const

theorem soft_mem {s x : ℝ} (hb : 1 ≤ b) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (hx : x ∈ Set.Icc 0 b) : soft s x ∈ Set.Icc s b := by
  unfold soft
  exact ⟨le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hs.2) hx.1),
    by nlinarith [mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.mpr hs.2),
      mul_le_mul_of_nonneg_left hb hs.1]⟩

theorem soft_uniform (b : ℝ) {ε : ℝ} (h : 0 < ε) :
    ∀ᶠ s in 𝓝 (0:ℝ), ∀ x ∈ Set.Icc 0 b, |phi (soft s x) - phi x| ≤ ε := by
  have hc : Continuous (Function.uncurry (fun s : ℝ => fun x : Set.Icc (0:ℝ) b =>
      phi (soft s x))) := phi_ct.comp (((continuous_const.sub continuous_fst).mul
        (continuous_subtype_val.comp continuous_snd)).add continuous_fst)
  filter_upwards [uniform_eval hc 0 h] with s hs x hx
  simpa [soft] using hs ⟨x,hx⟩

theorem Valid.blur (r : Valid L b) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Valid (push L (Selection.blur s)) b :=
  ⟨r.push_map (blur_ct s),r.ge,Supports.push_map r.supp (blur_ct s)
    (fun _ hw i => ⟨hs.1.trans (soft_mem r.ge hs (hw i)).1,(soft_mem r.ge hs (hw i)).2⟩)⟩

theorem valid_dummy (hb : 1 ≤ b) {t : ℝ} (ht : 0 ≤ t) :
    Valid (t • Selection.point (1 : S → ℝ)) b :=
  (Valid.point hb (fun _ => ⟨zero_le_one,hb⟩)).scale ht

theorem Valid.blur_finer (r : Valid L b) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Finer (push L (Selection.blur s))
      ((1-s) • L + (s * mass L) • Selection.point (1 : S → ℝ)) := by
  intro F hF
  have he (v : S → ℝ) : Selection.blur s v = (1-s) • v + s • (1 : S → ℝ) := by
    ext i
    simp [Selection.blur,soft]
  have hl : Continuous (fun v => (1-s) * F v) := continuous_const.mul hF.ct
  have hh : L (fun v => F (Selection.blur s v)) ≤ L (fun v => (1-s)*F v + s*F 1) := by
    apply Supports.le r.supp r.toRules (hF.ct.comp (blur_ct s)) (hl.add continuous_const)
    intro v hv
    rw [Function.comp_apply,he]
    exact hF.cv.2 (box_nn hv) (show (0:S → ℝ) ≤ 1 from zero_le_one)
      (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel _ _)
  rw [r.add hl continuous_const,r.left _ hF.ct,r.const] at hh
  change _ ≤ (1-s)*L F + (s*mass L)*F 1
  exact hh.trans_eq (by ring)

theorem observe_dummy (t : ℝ) (hf : Continuous f) (u : S → ℝ) :
    observe (t • Selection.point 1) f u = f u := by
  have he : drift (t • Selection.point (1 : S → ℝ)) = 1 := by
    ext i
    simp [drift,point]
  have hw (n : ℕ) : steps (point 1) n f u = f u := by
    rw [steps,batch_point]
    simp [show word (fun _ : Fin n => (1 : S → ℝ)) = 1 by ext; simp [word]]
  rw [observe,he,mul_one,mass_smul,mass_point,mul_one]
  have h : evolve (t • Selection.point 1) f u = exp t * f u := by
    rw [evolve,← (exp_series t).tsum_eq,← tsum_mul_right]
    exact tsum_congr fun n => by
      rw [series,(point_reg _).steps_scale _ hf,hw,div_mul_eq_mul_div]
  rw [h,← mul_assoc,← exp_add,neg_add_cancel,exp_zero,one_mul]

variable [Fintype S]

theorem Valid.update_dummy (r : Valid L b) {t : ℝ} (ht : 0 ≤ t) (p : Dist S) :
    update p (L + t • Selection.point 1) = update p L := by
  apply av_ext
  intro g hg
  rw [(r.plus (valid_dummy r.ge ht)).update_test p hg, r.update_test p hg,
    r.observe_rate (valid_dummy r.ge ht) (growth_weighted p hg)]
  exact congrArg (fun F => observe L F p) (funext (observe_dummy t (weighted_ct p hg)))

theorem Valid.blur_order (r : Valid L b) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1)
    (p : Dist S) : Below (update p (push L (Selection.blur s))) (update p L) := by
  have ht := mul_nonneg hs.1 r.mass_nn
  have l := r.scale (sub_nonneg.mpr hs.2)
  have he := (r.blur_finer hs).update_le (r.blur hs)
    (l.plus (valid_dummy r.ge ht)) p
  rw [l.update_dummy ht p] at he
  have h := l.below_add (r.scale hs.1) p
  rw [← add_smul,sub_add_cancel,one_smul] at h
  exact he.trans h

theorem E_blur (p : Dist S) (s : ℝ) (v : S → ℝ) :
    p.E (blur s v) = soft s (p.E v) := by
  rw [show blur s v = fun i => (1-s)*v i + s from rfl, p.add,p.const,p.left]
  rfl

theorem Valid.blur_cost (r : Valid L b) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1)
    (p : Dist S) {ε : ℝ} (h : ∀ x ∈ Set.Icc 0 b, |phi (soft s x) - phi x| ≤ ε) :
    |cost p (push L (Selection.blur s)) - cost p L| ≤ ε * mass L := by
  refine r.cost_dist (r.blur hs) p fun q => ?_
  have hc : Continuous (fun v => ridge (Selection.blur s v) q) :=
    (ridge_v q).comp (blur_ct s)
  change |L (fun v => ridge (Selection.blur s v) q) - L (fun v => ridge v q)| ≤ _
  rw [← r.sub hc (ridge_v q)]
  refine Supports.bound r.supp r.toRules (hc.sub (ridge_v q)) fun v hv => ?_
  change |ridge (Selection.blur s v) q - ridge v q| ≤ ε
  rw [ridge,E_blur,ridge]
  exact h _ (q.bounds hv)

end
end Selection

