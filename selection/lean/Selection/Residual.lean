module
public import Selection.EmpiricalChange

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
variable {ε : ℝ} {x : Dist (Config Q (n+1))} {y : Dist Q} {g : Dist Q → ℝ}

def newErr (p : Dist Q) (q : Dist (Config Q n)) (c : Q) (w : Copies Q n → ℝ) :=
  |diffMean q c (fun _ => 1) w| + likError p q w

def oldErr (p : Dist Q) (q : Dist (Config Q n)) (i : Fin n) (c : Q) (w : Copies Q n → ℝ) :=
  |p.E fun d => diffMean q d (indicator i c) w| + likError p q w

theorem newErr_mod (p : Dist Q) (q : Dist (Config Q n)) (c : Q) : Moderate (newErr p q c) :=
  (diff_mod _ _ _).abs.add (likError_mod _ _)

theorem oldErr_mod (p : Dist Q) (q : Dist (Config Q n)) (i : Fin n) (c : Q) :
    Moderate (oldErr p q i c) :=
  (Moderate.average p (F := fun d => diffMean q d (indicator i c))
    (fun _ => diff_mod _ _ _)).abs.add (likError_mod _ _)

theorem normalized_diff {S T r z D : ℝ} (hS : 0 ≤ S) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (hd : |S*r - T*z| ≤ D) : S * |r-z| ≤ D + |S-T| := by
  conv_lhs => rw [← abs_of_nonneg hS,← abs_mul,mul_sub]
  refine (abs_sub_le _ (T*z) _).trans (add_le_add hd ?_)
  rw [← sub_mul,abs_mul,abs_sub_comm,abs_of_nonneg hz.1]
  exact mul_le_of_le_one_right (abs_nonneg _) hz.2

theorem new_error (p : Dist Q) (q : Dist (Config Q n)) (c : Q) (hw : 0 ≤ w) :
    newLik p q w * |marg (newPost p q w) 0 c - msgPost p w c| ≤ newErr p q c w := by
  refine normalized_diff (new_nn p q hw) ⟨(msgPost p w).nn c,(msgPost p w).le c⟩ ?_
  rw [fresh_identity _ _ hw,abs_mul,abs_of_nonneg (p.nn c)]
  exact mul_le_of_le_one_left (abs_nonneg _) (p.le c)

theorem old_error (p : Dist Q) (q : Dist (Config Q n)) (i : Fin n) (c : Q) (hw : 0 ≤ w) :
    newLik p q w * |marg (newPost p q w) i.succ c - marg q i c| ≤ oldErr p q i c w := by
  refine normalized_diff (new_nn p q hw) ⟨(marg q i).nn c,(marg q i).le c⟩ ?_
  rw [old_identity _ _ hw]

theorem Bridge.newErr_le (h : Bridge P q b B D) (p : Dist Q) (c : Q) :
    refMean P (newErr p q c) ≤ 2*√D := by
  unfold newErr
  rw [h.valid.ref_add (diff_mod _ _ _).abs.growth (likError_mod _ _).growth,two_mul]
  exact add_le_add (h.diff _ (fun _ => by simp)) (h.likError_le p)

theorem Bridge.oldErr_le (h : Bridge P q b B D) (p : Dist Q) (i : Fin n) (c : Q) :
    refMean P (oldErr p q i c) ≤ 2*√D := by
  have hg := Moderate.average p (F := fun d => diffMean q d (indicator i c))
    (fun _ => diff_mod _ _ _)
  unfold oldErr
  rw [h.valid.ref_add hg.abs.growth (likError_mod _ _).growth,two_mul]
  refine add_le_add (h.mix _ ?_) (h.likError_le p)
  intro z
  rw [indicator,abs_of_nonneg ((atom c).nn _)]
  exact (atom c).le _

variable [NeZero n]

def residual (p : Dist Q) (q : Dist (Config Q n)) (w : Copies Q n → ℝ) :=
  1/((n:ℝ)+1) * newLik p q w + (∑ c, newErr p q c w) +
    (uni n).E (fun i => ∑ c, oldErr p q i c w)

theorem residual_mod (p : Dist Q) (q : Dist (Config Q n)) : Moderate (residual p q) :=
  (((new_mod p q).left _).add (Moderate.sum _ (F := newErr p q)
    (fun _ _ => newErr_mod _ _ _))).add
  (Moderate.average (uni n) (F := fun i w => ∑ c, oldErr p q i c w)
    (fun i => Moderate.sum _ (F := oldErr p q i) (fun _ _ => oldErr_mod _ _ _ _)))

theorem residual_bound (p : Dist Q) (q : Dist (Config Q n)) (hw : 0 ≤ w) :
    newLik p q w * changeSize q (newPost p q w) (msgPost p w) ≤ residual p q w := by
  rw [changeSize,residual,mul_add,mul_add,mul_comm (newLik p q w) (1/((n:ℝ)+1)),
    delta,mul_sum,← Dist.left]
  refine add_le_add (add_le_add le_rfl (sum_le_sum fun c _ => new_error _ _ _ hw)) ?_
  apply Dist.mono
  intro i
  rw [delta,mul_sum]
  exact sum_le_sum fun c _ => old_error _ _ _ _ hw

theorem Bridge.residual_le (h : Bridge P q b B D) (p : Dist Q) :
    refMean P (residual p q) ≤ 1/((n:ℝ)+1) + 4*(Fintype.card Q:ℝ)*√D := by
  let G := fun i w => ∑ c, oldErr p q i c w
  have hg (i) : Moderate (G i) := Moderate.sum _ (F := oldErr p q i)
    fun _ _ => oldErr_mod _ _ _ _
  have hn := Moderate.sum univ (F := newErr p q) (fun _ _ => newErr_mod _ _ _)
  have he (i) : refMean P (G i) ≤ Fintype.card Q * (2*√D) := by
    unfold G
    rw [h.valid.ref_sum _ (F := oldErr p q i) (fun _ _ => (oldErr_mod _ _ _ _).growth)]
    exact (sum_le_sum fun c _ => h.oldErr_le p i c).trans_eq (by simp)
  have he' : (uni n).E (fun i => refMean P (G i)) ≤ Fintype.card Q * (2*√D) :=
    ((uni n).mono he).trans_eq (Dist.const _ _)
  have hd : (∑ c, refMean P (newErr p q c)) ≤ Fintype.card Q * (2*√D) :=
    (sum_le_sum fun c _ => h.newErr_le p c).trans_eq (by simp)
  unfold residual
  rw [h.valid.ref_add (((new_mod p q).left _).add hn).growth
      (Moderate.average (uni n) hg).growth,
    h.valid.ref_add ((new_mod p q).left _).growth hn.growth,h.valid.ref_left (new_mod _ _).ct,
    h.new_mean,h.valid.ref_sum _ (F := newErr p q) (fun _ _ => (newErr_mod _ _ _).growth),
    h.valid.ref_average _ (F := G) (fun i => (hg i).growth)]
  linarith

end
end Selection

