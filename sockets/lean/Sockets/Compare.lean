module
public import Sockets.Chain

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S : Type} {L K M N : Rate S} {a b d : ℝ} {u v : S → ℝ}

variable [Fintype S] {p q : Dist S} {f g : Dist S → ℝ} {μ ν : Trial S}

/-- Clamping is used only to represent the reference on its compact support. -/
def restrictBox (S : Type) (b : ℝ) (hb : 0 ≤ b) (v : S → ℝ) : ↥(box S 0 b) :=
  ⟨fun i => min b (max 0 (v i)),fun _ =>
    ⟨le_min hb (le_max_left _ _),min_le_left _ _⟩⟩

theorem Chan.represent (r : Chan L b) :
    ∃ m : ProbabilityMeasure (↥(box S 0 b)), ∀ F : (S → ℝ) → ℝ, Continuous F →
      (∫ x, F x.val ∂(m : Measure (↥(box S 0 b)))) = L F := by
  let : CompactSpace (↥(box S 0 b)) := isCompact_iff_compactSpace.mp (compact_box S 0 b)
  let c := restrictBox S b r.nn
  have hc : Continuous c := Continuous.subtype_mk
    (continuous_pi fun i => continuous_const.min (continuous_const.max (continuous_apply i))) _
  have rm := r.toMean.map hc
  obtain ⟨m,hm⟩ := (UnitEval.of_rules rm.toRules rm.pos rm.unit).represent
  refine ⟨m,fun F hF => ?_⟩
  rw [hm (fun x => F x.val) (hF.comp continuous_subtype_val)]
  apply Supports.eq r.supp r.toRules (hF.comp (continuous_subtype_val.comp hc)) hF
  intro v hv
  exact congrArg F (show (c v).val = v from funext fun i =>
    (congrArg (min b) (max_eq_right (hv i).1)).trans (min_eq_right (hv i).2))

theorem Chan.base (r : Chan L b) : Finer skipObs L := by
  intro F hF
  obtain ⟨m,hm⟩ := r.represent
  let X := (Subtype.val : ↥(box S 0 b) → S → ℝ)
  let : CompactSpace (↥(box S 0 b)) := isCompact_iff_compactSpace.mp (compact_box S 0 b)
  have hc : Continuous X := continuous_subtype_val
  have hi : Integrable X (m : Measure (↥(box S 0 b))) := hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have he : (∫ q, X q ∂(m : Measure (↥(box S 0 b)))) = 1 := by
    funext i
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => ℝ) i).integral_comp_comm
      hi).symm.trans ((hm _ (continuous_apply i)).trans (r.coord i))
  have hg : Integrable (F ∘ X) (m : Measure (↥(box S 0 b))) :=
    (hF.ct.comp hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hn : ∀ᵐ q ∂(m : Measure (↥(box S 0 b))), X q ∈ Set.Ici 0 := Eventually.of_forall fun q => box_nn q.2
  have hj := hF.cv.map_integral_le hF.ct.continuousOn isClosed_Ici hn hi hg
  rw [he] at hj
  exact hj.trans_eq (hm F hF.ct)

theorem compare_out (r : Chan L a) (s : Chan K b) (h : Finer L K) (p : Dist S) :
    Below (out p L) (out p K) := by
  intro f hf
  rw [r.out_test p hf.ct,s.out_test p hf.ct]
  exact h _ ((show ConeTest (weighted p f) from
    ⟨weighted_ct p hf.ct,c_perspective p hf⟩).mul_arg p.nn)

omit [Fintype S] in
theorem compare_left (r : Chan L a) (s : Chan K b) (v : Chan M d) (h : Finer L K) :
    Finer (M ⋆ₛ L) (M ⋆ₛ K) := by
  intro F hF
  have hc : Continuous (Function.uncurry (fun u w : S → ℝ => F (u*w))) :=
    hF.ct.comp (continuous_fst.mul continuous_snd)
  exact Supports.le v.supp v.toRules (r.vary hc) (s.vary hc)
    fun _ hu => h _ (hF.mul_arg (box_nn hu))

omit [Fintype S] in
theorem compare_right (r : Chan L a) (s : Chan K b) (v : Chan M d) (h : Finer L K) :
    Finer (L ⋆ₛ M) (K ⋆ₛ M) := by
  intro F hF
  rw [(r.flip v).test _ hF.ct,(s.flip v).test _ hF.ct]
  exact compare_left r s v h F hF

omit [Fintype S] in
theorem compare_both {e : ℝ} (r : Chan L a) (s : Chan K b) (v : Chan M d)
    (w : Chan N e) (h : Finer L K) (j : Finer M N) :
    Finer (L ⋆ₛ M) (K ⋆ₛ N) :=
  (compare_right r s v h).trans (compare_left v w s j)
end
end Sockets

