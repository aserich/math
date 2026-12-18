module
public import Selection.Fluctuation

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S X Y : Type} {L K : Rate S} {a b s : ℝ} {f : (S → ℝ) → ℝ}

theorem project_observe (L : Rate S) (α : X → S) (u : X → ℝ) (F : (X → ℝ) → ℝ) :
    observe (pull L α) F u =
      observe L (fun v => F (u * (v ∘ α))) 1 := by
  rw [observe,observe,pull,mass_push,one_mul]
  unfold evolve series
  refine congrArg (_ * ·) (tsum_congr fun d : ℕ => congrArg (· / (d.factorial:ℝ)) ?_)
  rw [steps,batch_push,steps]
  apply congrArg (batch L d)
  funext w
  rw [mul_assoc]
  rfl

def dummy (S : Type) (s : ℝ) : Rate S := s • point 1

theorem dummy_valid (S : Type) (hs : 0 ≤ s) (hb : 1 ≤ b) : Valid (dummy S s) b :=
  (Valid.point hb (v := (1 : S → ℝ)) (fun _ => ⟨zero_le_one,hb⟩)).scale hs

theorem dummy_steps (s : ℝ) (d : ℕ) (u : S → ℝ) (f : (S → ℝ) → ℝ) :
    steps (dummy S s) d f u = s^d * f u := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [steps_succ]
    change s * steps (dummy S s) d f (u*1) = _
    rw [mul_one,ih,pow_succ',mul_assoc]

theorem dummy_observe (S : Type) (s : ℝ) (f : (S → ℝ) → ℝ) :
    observe (dummy S s) f = f := by
  ext u
  have hd : drift (dummy S s) = 1 := by
    funext i
    change exp (s * (1-(1 : S → ℝ) i)) = 1
    simp
  rw [observe,hd,mul_one,evolve]
  simp only [series,dummy_steps,mul_div_right_comm _ (f u),tsum_mul_right,(exp_series s).tsum_eq]
  rw [dummy,mass_smul,mass_point,mul_one]
  rw [← mul_assoc,← exp_add,neg_add_cancel,exp_zero,one_mul]

theorem Valid.observe_dummy (r : Valid L b) (hs : 0 ≤ s) [Fintype S]
    (hf : Growth f) (u : S → ℝ) : observe (L + dummy S s) f u = observe L f u := by
  rw [r.observe_rate (dummy_valid S hs r.ge) hf,dummy_observe]

theorem Same.cost_eq [Fintype S] (h : Same L K) (r : Valid L b) (p : Dist S) :
    cost p L = cost p K := h.observe_eq r.toRegular score_ct _

theorem Same.update_eq [Fintype S] (h : Same L K) (r : Valid L b) (k : Valid K a)
    (p : Dist S) : update p L = update p K := by
  apply av_ext
  intro g hg
  rw [r.update_test p hg,k.update_test p hg]
  exact h.observe_eq r.toRegular (weighted_ct p hg) _

theorem project_eq [Fintype X] (L : Rate S) (α : X → S) (K : Rate X)
    (he : Same (pull L α) K) (r : Valid L b)
    {F : (X → ℝ) → ℝ} (hf : Continuous F) (u : X → ℝ) :
    observe L (fun v => F (u * (v ∘ α))) 1 = observe K F u := by
  rw [← project_observe]
  exact he.observe_eq (r.pull α).toRegular hf u

end
end Selection

