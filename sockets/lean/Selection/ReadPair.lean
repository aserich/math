module
public import Selection.Reading

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Dist Q}
  {W : (Fin k → Q) → ℝ} {L : Rate Q} {R : Rate (Config Q n)}
variable {q : Dist (Config Q n)} {ρ : Trial (Config Q n)} {v : Q → ℝ}
variable {K : Rate Q} {N m d : ℕ} {h δ s : ℝ}
variable {U : Rate (Config Q (n+1))} {T B : ℝ}
variable {P : Rate (Copies Q n)} {F : Config Q n → ℝ} {c : Q}
variable {w : Copies Q n → ℝ}

def newLik (p : Dist Q) (q : Dist (Config Q n)) : (Copies Q n → ℝ) → ℝ :=
  lik (adjoin p q) Sum.inl
def msgLik (p : Dist Q) (w : Copies Q n → ℝ) := lik p ideal w
def newPost (p : Dist Q) (q : Dist (Config Q n)) : (Copies Q n → ℝ) → Dist (Config Q (n+1)) :=
  postAt (adjoin p q) Sum.inl
def msgPost (p : Dist Q) (w : Copies Q n → ℝ) := postAt p ideal w

theorem new_nn (p : Dist Q) (q : Dist (Config Q n)) (hw : 0 ≤ w) :
    0 ≤ newLik p q w := lik_nn _ _ hw

theorem msg_nn (p : Dist Q) (hw : 0 ≤ w) : 0 ≤ msgLik p w := lik_nn _ _ hw

theorem new_mod (p : Dist Q) (q : Dist (Config Q n)) : Moderate (newLik p q) := lik_mod _ _
theorem msg_mod (p : Dist Q) (n : ℕ) : Moderate (msgLik (n := n) p) := lik_mod _ _

theorem lik_diff (p : Dist Q) (q : Dist (Config Q n)) (w : Copies Q n → ℝ) :
    newLik p q w - msgLik p w = p.E fun c => diffMean q c (fun _ => 1) w := by
  simp only [newLik,msgLik,lik,adjoin_E,Function.comp_apply,diffMean,one_mul,q.sub,q.const,p.sub]
  rfl

theorem Bridge.new_mean (h : Bridge P q b B D) (p : Dist Q) :
    refMean P (newLik p q) = 1 := h.valid.ref_marginal _ _

theorem Bridge.new_sq (h : Bridge P q b B D) (p : Dist Q) :
    refMean P (fun w => newLik p q w ^ 2) ≤ replicaCap b B :=
  h.valid.ref_marginal_sq h.cap _ _

theorem Bridge.lik_sq (h : Bridge P q b B D) (p : Dist Q) :
    refMean P (fun w => (newLik p q w - msgLik p w)^2) ≤ D := by
  simp only [lik_diff]
  exact h.mix_sq _ (fun _ => by simp)

def likError (p : Dist Q) (q : Dist (Config Q n)) (w : Copies Q n → ℝ) :=
  |newLik p q w - msgLik p w|

theorem likError_mod (p : Dist Q) (q : Dist (Config Q n)) :
    Moderate (likError p q) := ((new_mod _ _).sub (msg_mod _ _)).abs

theorem Bridge.likError_le (h : Bridge P q b B D) (p : Dist Q) :
    refMean P (likError p q) ≤ √D :=
  h.valid.ref_abs ((new_mod _ _).sub (msg_mod _ _)) (h.lik_sq p)

theorem new_marg (p : Dist Q) (q : Dist (Config Q n)) (hw : 0 ≤ w) (i : Fin (n+1)) (c : Q) :
    newLik p q w * marg (newPost p q w) i c =
      p.E (fun x => q.E fun z => w (actual x z) * indicator i c (Fin.cons x z)) := by
  rw [← marg_indicator,newLik,newPost,lik_post_E _ _ hw,adjoin_E]
  rfl

theorem fresh_identity (p : Dist Q) (q : Dist (Config Q n)) (hw : 0 ≤ w) (c : Q) :
    newLik p q w * marg (newPost p q w) 0 c - msgLik p w * msgPost p w c =
      p c * diffMean q c (fun _ => 1) w := by
  rw [new_marg p q hw,msgLik,msgPost,lik_post _ _ hw]
  have he (x : Q) (z : Config Q n) : indicator 0 c (Fin.cons x z) = atom c x := by
    rw [indicator,Fin.cons_zero]
  simp only [he,q.right,diffMean,one_mul,q.sub,q.const,mul_sub]
  congr 1
  classical
  simp [Dist.E,atom_apply,mul_ite]

theorem old_identity (p : Dist Q) (q : Dist (Config Q n)) (hw : 0 ≤ w) (i : Fin n) (c : Q) :
    newLik p q w * marg (newPost p q w) i.succ c - msgLik p w * marg q i c =
      p.E fun x => diffMean q x (indicator i c) w := by
  rw [new_marg p q hw,msgLik,lik,← p.right,← p.sub]
  apply p.eq
  intro x
  have he (z : Config Q n) : indicator i.succ c (Fin.cons x z) = indicator i c z := by
    simp only [indicator,Fin.cons_succ]
  simp only [he,diffMean,mul_sub,q.sub,q.right,marg_indicator,Function.comp_apply]
  simp only [mul_comm]

end
end Selection

