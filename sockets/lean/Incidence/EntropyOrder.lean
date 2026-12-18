module
public import Incidence.ErasureFormula

@[expose] public section
open Sockets Selection OnePool Finset Filter Real Topology
noncomputable section
namespace Codes.BEC
open Codes.Density Codes.Density.Xor
variable {k d m : ℕ} {u : ℝ} {x : Fin k → ℝ}


/- An entropy increment uniform in the prior. It composes across bits
even when the code imposes arbitrary correlations among them. -/
variable {S Z : Type} [Fintype S] [Fintype Z] {a b c d' : ℝ} {M L K R : Rate S}

def Increment (L K : Rate S) (c : ℝ) :=
  ∀ p : Selection.Dist S, remaining p L ≤ remaining p K ∧ remaining p K ≤ remaining p L + c

theorem Increment.pullback (l : Chan L a) (r : Chan K b)
    (h : Increment L K c) (g : Z → S) : Increment (pull L g) (pull K g) c := by
  intro p
  have hc := h (p.image g)
  have he (A : Rate S) : known p (pull A g) = known (p.image g) A := by
    rw [known,known,Selection.Dist.image_E]
    rfl
  rw [l.site_entropy,r.site_entropy] at hc
  rw [(l.lift_map g).site_entropy,(r.lift_map g).site_entropy,
    gain_pull,gain_pull,he,he]
  constructor <;> linarith [hc.1,hc.2]

theorem Increment.after (l : Chan L a) (r : Chan K b) (hs : Chan M d')
    (h : Increment L K c) : Increment (M ⋆ₛ L) (M ⋆ₛ K) c := by
  intro p
  unfold remaining
  rw [hs.tower l _ entropy_ct,hs.tower r _ entropy_ct]
  have hl := (av_ct entropy_ct).comp l.out_ct
  have hr := (av_ct entropy_ct).comp r.out_ct
  refine ⟨av_mono _ hl hr fun q => (h q).1,?_⟩
  have hm := av_mono (out p M) hr (hl.add (continuous_const (y:=c))) fun q => (h q).2
  exact hm.trans_eq ((av_add _ hl continuous_const).trans (congrArg (_ + ·) (av_const _ c)))

theorem Increment.before (l : Chan L a) (r : Chan K b) (hs : Chan M d')
    (h : Increment L K c) : Increment (L ⋆ₛ M) (K ⋆ₛ M) c := by
  intro p
  unfold remaining
  rw [same_out (l.both hs) (hs.both l) (l.flip hs),same_out (r.both hs) (hs.both r) (r.flip hs)]
  exact h.after l r hs p

theorem Increment.stack {D E : Fin k → Rate S} {c : Fin k → ℝ} (ha : 1 ≤ a)
    (l : ∀ i, Chan (D i) a) (r : ∀ i, Chan (E i) a) (h : ∀ i, Increment (D i) (E i) (c i)) :
    Increment (Sockets.stack D) (Sockets.stack E) (∑ i, c i) := by
  induction k with
  | zero => intro p;simp
  | succ k ih =>
    have hl (i : Fin k) : Chan (Fin.tail D i) a := l i.succ
    have hr (i : Fin k) : Chan (Fin.tail E i) a := r i.succ
    have ht := ih (c:=Fin.tail c) hl hr (fun i => h i.succ)
    rw [stack_next,stack_next,Fin.sum_univ_succ]
    intro p
    have h₁ := (h 0).before (l 0) (r 0) (stack_chan ha hl) p
    have h₂ := ht.after (stack_chan ha hl) (stack_chan ha hr) (r 0) p
    refine ⟨h₁.1.trans h₂.1,h₂.2.trans ?_⟩
    rw [← add_assoc]
    exact add_le_add_left h₁.2 _


theorem erased (t : Pr) (p : Bias) :
    remaining p (localTest (Erasure.bec t.property)) = t.val * entropy p := by
  let L := Erasure.bec t.property
  rw [remaining,(local_block _).out_test _ entropy_ct,localTest,draw,Selection.Dist.uniform_E]
  let w := fun y => (p : Bool → ℝ)*(fun x => (Fintype.card (Option Bool):ℝ)* L x y)
  have he : w none = (3*t.val) • (p : Bool → ℝ) := by
    funext x
    simp [w,L,Erasure.bec_eval];ring
  have ha (u : Bool) : w (some u) = (3*((1-t.val)*p u)) • (atom u : Bool → ℝ) := by
    funext x
    cases u <;> cases x <;> norm_num [w,L,Erasure.bec_eval,atom_apply] <;> ring
  have hz (u : Bool) : entropy (atom u) = 0 := by simp [entropy,Selection.Dist.atom_E,atom_apply]
  have hn (u) : 0 ≤ 3 * ((1-t.val) * p u) :=
    mul_nonneg (by norm_num) (mul_nonneg (sub_nonneg.mpr t.property.2) (p.nn _))
  change (∑ y, weighted p entropy (w y)) / _ = _
  rw [Fintype.sum_option,Fintype.sum_bool,he,ha,ha,
    weighted_scale p entropy p.nn (mul_nonneg (by norm_num) t.property.1),
    weighted_scale p entropy (Selection.Dist.nn (atom true)) (hn _),
    weighted_scale p entropy (Selection.Dist.nn (atom false)) (hn _),
    weighted_dist,weighted_dist,weighted_dist,hz,hz]
  norm_num
  ring

theorem single {u v : Pr} (h : u.val ≤ v.val) :
    Increment (localTest (Erasure.bec u.property)) (localTest (Erasure.bec v.property))
      ((v.val-u.val)*log 2) := by
  intro p
  have hn : 0 ≤ entropy p :=
    neg_nonneg.mpr (sum_nonpos fun i _ =>
      mul_nonpos_of_nonneg_of_nonpos (p.nn i) (Real.log_nonpos (p.nn i) (p.le i)))
  have hb : entropy p ≤ log 2 := by
    have hu := entropy_le (p:=p) (q:=fair) (by intro i _;rw [Erasure.fair_eval];norm_num)
    simpa [Erasure.fair_eval,log_div] using hu
  rw [erased,erased]
  exact ⟨mul_le_mul_of_nonneg_right h hn,
    by linarith [mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr h)]⟩
end Codes.BEC
