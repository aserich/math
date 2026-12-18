module
public import Sockets.Typed

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S T Q Y : Type} [Fintype S] [Fintype T] {k d m n : ℕ} {a b c h A B t δ ε η : ℝ}
  {L K U V : Rate S} {D E : Fin k → Rate S} {u : Fin k → ℝ}

def GainClose (L K : Rate S) (ε : ℝ) := ∀ p : Dist S, |gain L p - gain K p| ≤ ε

theorem GainClose.pullback (h : GainClose L K ε) (v : T → S) :
    GainClose (pull L v) (pull K v) ε := by
  intro p
  rw [gain_pull,gain_pull]
  exact h _

theorem GainClose.extension (h : GainClose L K ε) (l : Chan L a) (r : Chan K b)
    (s : Chan U c) : GainClose (U ⋆ₛ L) (U ⋆ₛ K) ε := by
  intro p
  rw [s.chain l,s.chain r,add_sub_add_left_eq_sub,← av_sub _ l.gain_ct r.gain_ct]
  exact av_bound _ (l.gain_ct.sub r.gain_ct) h

theorem GainClose.both (f : GainClose L K ε) (g : GainClose U V η)
    (l : Chan L a) (r : Chan K b) (s : Chan U A) (v : Chan V B) :
    GainClose (L ⋆ₛ U) (K ⋆ₛ V) (ε + η) := by
  intro p
  refine (abs_sub_le _ (gain (K ⋆ₛ U) p) _).trans (add_le_add ?_ (g.extension s v r p))
  rw [same_gain (l.flip s),same_gain (r.flip s)]
  exact f.extension l r s p

theorem GainClose.many (f : ∀ i, GainClose (D i) (E i) (u i))
    (ha : 1 ≤ a) (hb : 1 ≤ b) (h : ∀ i, Chan (D i) a) (r : ∀ i, Chan (E i) b) :
    GainClose (stack D) (stack E) (∑ i, u i) := by
  induction k with
  | zero => intro p;simp
  | succ k ih =>
    have hx (i : Fin k) : Chan (Fin.tail D i) a := h i.succ
    have hy (i : Fin k) : Chan (Fin.tail E i) b := r i.succ
    rw [stack_next,stack_next,Fin.sum_univ_succ]
    exact (f 0).both (ih (u := Fin.tail u) (fun i => f i.succ) hx hy)
      (h 0) (r 0) (stack_chan ha hx) (stack_chan hb hy)

omit [Fintype S] in
theorem Chan.softened (l : Chan L b) (hs : t ∈ Set.Icc (0:ℝ) 1) :
    Chan (push L (Selection.blur t)) b := by
  refine ⟨l.blur hs,l.unit,fun i => ?_⟩
  change L (fun v => (1-t)*v i + t) = 1
  rw [l.add (f := fun v => (1-t)*v i) (continuous_const.mul (continuous_apply i)) continuous_const,l.mean_const,
    l.left _ (continuous_apply i),l.coord,mul_one,sub_add_cancel]

omit [Fintype S] in
theorem Block.softened (l : Block L b) (hs : t ∈ Set.Icc (0:ℝ) 1) :
    Block (push L (Selection.blur t)) b :=
  ⟨l.toChan.softened hs,l.atom.comp _,fun h => l.ord fun _ hw => h _ fun i =>
    ⟨hs.1.trans (soft_mem l.ge hs (hw i)).1,(soft_mem l.ge hs (hw i)).2⟩⟩

theorem Chan.soft_gain (l : Chan L b)
    (h : ∀ x ∈ Set.Icc 0 b, |phi (soft t x) - phi x| ≤ ε) :
    GainClose (push L (Selection.blur t)) L ε := by
  intro p
  have hc : Continuous (fun v => ridge (Selection.blur t v) p) :=
    (ridge_v p).comp (blur_ct t)
  change |L (fun v => ridge (Selection.blur t v) p) - L (fun v => ridge v p)| ≤ _
  rw [← l.sub hc (ridge_v p)]
  refine le_trans (Supports.bound l.supp l.toRules (hc.sub (ridge_v p)) (c := ε) ?_) ?_
  · intro v hv
    change |ridge (Selection.blur t v) p - ridge v p| ≤ ε
    rw [ridge,E_blur,ridge]
    exact h _ (p.bounds hv)
  rw [l.unit,mul_one]

end
end Sockets

