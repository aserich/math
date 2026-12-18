module
public import Selection.Order

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S : Type} {u v : S → ℝ} {L K : Rate S} {a b c : ℝ} {f g : (S → ℝ) → ℝ}

structure ConeTest (f : (S → ℝ) → ℝ) : Prop where
  ct : Continuous f
  cv : ConvexOn ℝ (Set.Ici 0) f

def Finer (L K : Rate S) : Prop := ∀ f, ConeTest f → L f ≤ K f

theorem Finer.refl (L : Rate S) : Finer L L := fun _ _ => le_rfl

theorem Finer.trans {J : Rate S} (h : Finer L K) (j : Finer K J) : Finer L J :=
  fun f hf => (h f hf).trans (j f hf)

theorem Finer.add {M N : Rate S} (h : Finer L K) (j : Finer M N) :
    Finer (L+M) (K+N) := fun f hf => add_le_add (h f hf) (j f hf)

theorem Finer.scale (h : Finer L K) (ha : 0 ≤ a) : Finer (a • L) (a • K) :=
  fun f hf => mul_le_mul_of_nonneg_left (h f hf) ha

theorem Finer.mass_eq (h : Finer L K) (r : Regular L) (k : Regular K) :
    mass L = mass K := by
  have hh (x : ℝ) := h (fun _ => x) ⟨continuous_const,convexOn_const _ (convex_Ici _)⟩
  have h' := hh (-1)
  rw [r.const,k.const,neg_one_mul,neg_one_mul] at h'
  exact le_antisymm (hh 1) (neg_le_neg_iff.mp h')

theorem ctCoord (i : S) (c : ℝ) : ConeTest (fun v : S → ℝ => c * v i) := by
  refine ⟨continuous_const.mul (continuous_apply i),convex_Ici _,?_⟩
  intro u _ v _ a b _ _ _
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  exact le_of_eq (by ring)

theorem Finer.drift_eq (h : Finer L K) (r : Regular L) (k : Regular K) :
    drift L = drift K := by
  ext i
  have hh (c : ℝ) := h _ (ctCoord i c)
  have he (c : ℝ) : c * L (fun v => v i) ≤ c * K (fun v => v i) := by
    rw [← r.left _ (continuous_apply i),← k.left _ (continuous_apply i)]
    exact hh c
  have hi : L (fun v => v i) = K (fun v => v i) := by linarith [he 1,he (-1)]
  rw [r.drift_eq,k.drift_eq,h.mass_eq r k,hi]

theorem ConeTest.mul_arg (h : ConeTest f) (hu : 0 ≤ u) :
    ConeTest (fun v => f (u * v)) := by
  refine ⟨h.ct.comp (continuous_const.mul continuous_id),convex_Ici _,?_⟩
  intro v hv w hw a b ha hb he
  dsimp only
  rw [mul_add,mul_smul_comm,mul_smul_comm]
  exact h.cv.2 (mul_nonneg hu (show 0 ≤ v from hv)) (mul_nonneg hu (show 0 ≤ w from hw))
    ha hb he

theorem ConeTest.steps (h : ConeTest f) (r : Valid L b) (d : ℕ) :
    ConeTest (Selection.steps L d f) := by
  refine ⟨r.steps_ct d h.ct,convex_Ici _,?_⟩
  intro u hu v hv a c ha hc he
  let G := fun u (w : Fin d → S → ℝ) => f (u * word w)
  have hg (u) : Continuous (G u) := h.ct.comp (continuous_const.mul (word_ct d))
  unfold Selection.steps
  simp only [smul_eq_mul]
  have hb := (r.batch_reg d).toRules
  rw [← hb.left a (hg u), ← hb.left c (hg v),
    ← hb.add (f := fun w => a * G u w) (g := fun w => c * G v w)
      (continuous_const.mul (hg u)) (continuous_const.mul (hg v))]
  apply Supports.le (Supports.batch_s r.supp r.toRegular d) hb (hg _) (continuous_const.mul
    (hg u) |>.add (continuous_const.mul (hg v)))
  intro w hw
  have hpos := box_nn (word_box hw)
  unfold G
  rw [add_mul,smul_mul_assoc,smul_mul_assoc]
  exact h.cv.2 (mul_nonneg (show 0 ≤ u from hu) hpos)
    (mul_nonneg (show 0 ≤ v from hv) hpos) ha hc he

theorem Finer.steps_le (h : Finer L K) (r : Valid L a) (k : Valid K b)
    (hf : ConeTest f) (hu : 0 ≤ u) (d : ℕ) :
    steps L d f u ≤ steps K d f u := by
  induction d generalizing u with
  | zero => simp
  | succ d ih =>
    rw [steps_succ,steps_succ]
    have h1 := (hf.steps r d).mul_arg hu
    have h2 := (hf.steps k d).mul_arg hu
    exact (h _ h1).trans (Supports.le k.supp k.toRules h1.ct h2.ct
      fun _ hw => ih (mul_nonneg hu (box_nn hw)))

variable [Fintype S]

theorem Finer.observe_le (h : Finer L K) (r : Valid L a) (k : Valid K b)
    (hf : ConeTest f) (hg : Growth f) (hu : 0 ≤ u) :
    observe L f u ≤ observe K f u := by
  rw [observe,observe,h.mass_eq r.toRegular k.toRegular,h.drift_eq r.toRegular k.toRegular]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  exact (r.series_sm hg _).tsum_le_tsum (fun d => div_le_div_of_nonneg_right
    (h.steps_le r k hf (mul_nonneg hu (drift_nn K)) d) (by positivity)) (k.series_sm hg _)

theorem Finer.update_le (h : Finer L K) (r : Valid L a) (k : Valid K b)
    (p : Dist S) : Below (update p L) (update p K) := by
  intro f hf
  rw [r.update_test p hf.ct,k.update_test p hf.ct]
  exact h.observe_le r k ⟨weighted_ct p hf.ct,c_perspective p hf⟩ (growth_weighted p hf.ct) p.nn

theorem Valid.below_add (r : Valid L a) (k : Valid K b)
    (p : Dist S) : Below (update p L) (update p (L+K)) := by
  intro f hf
  rw [r.tower k p hf.ct]
  exact av_mono _ hf.ct ((av_ct hf.ct).comp k.update_ct)
    fun q => bary_jensen (k.update_bary q) hf

end
end Selection

