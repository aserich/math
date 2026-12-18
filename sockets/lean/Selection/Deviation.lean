module
public import Selection.LogClip

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S : Type} [Fintype S] {p q : Dist S} {L K : Rate S} {a b : ℝ}
  {u v : S → ℝ} {f g : Dist S → ℝ}

theorem Growth.abs {F : (S → ℝ) → ℝ} (h : Growth F) : Growth fun u => |F u| := by
  obtain ⟨C,hC,hc⟩ := h.quad
  exact ⟨h.ct.abs,C,hC,fun {_} hU {_} hv => (abs_abs _).trans_le (hc hU hv)⟩

theorem growth_total_sq : Growth fun v : S → ℝ => total v ^ 2 := by
  refine ⟨total_ct.pow _,1,zero_le_one,?_⟩
  intro U _ u hu
  rw [abs_pow,one_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) ((total_bound u).trans hu) _

theorem Valid.observe_abs {F : (S → ℝ) → ℝ} (r : Valid L b) (h : Growth F) (hu : 0 ≤ u) :
    |observe L F u| ≤ observe L (fun v => |F v|) u := by
  apply abs_le.mpr
  rw [neg_le,← neg_one_mul,← r.observe_left h.ct]
  exact ⟨r.observe_le (h.left (-1)) h.abs hu (fun _ _ => by rw [neg_one_mul]; exact neg_le_abs _),
    r.observe_le h h.abs hu (fun _ _ => le_abs_self _)⟩

/-- Average a scalar observable of the output likelihood ratio under the
    planted observation distribution. -/
def trueAv (p : Dist S) (L : Rate S) (F : ℝ → ℝ) :=
  observe L (fun u => total u * F (total u)) p

variable {F G : ℝ → ℝ}

theorem BTest.truth (h : BTest F) : Growth (fun u : S → ℝ => total u * F (total u)) :=
  (h.comp total_ct).times_growth growth_total

theorem Valid.true_const (r : Valid L b) (p : Dist S) (c : ℝ) :
    trueAv p L (fun _ => c) = c := by
  rw [trueAv]
  simp only [mul_comm _ c,r.observe_left total_ct,r.observe_total,total_dist,mul_one]

theorem Valid.true_add (r : Valid L b) (p : Dist S) (h : BTest F) (j : BTest G) :
    trueAv p L (fun x => F x + G x) = trueAv p L F + trueAv p L G := by
  simp only [trueAv,mul_add,r.observe_add h.truth j.truth]

theorem Valid.true_sub (r : Valid L b) (p : Dist S) (h : BTest F) (j : BTest G) :
    trueAv p L (fun x => F x - G x) = trueAv p L F - trueAv p L G := by
  simp only [trueAv,mul_sub,r.observe_sub h.truth j.truth]

theorem Valid.true_left (r : Valid L b) (p : Dist S) (h : BTest F) (c : ℝ) :
    trueAv p L (fun x => c * F x) = c * trueAv p L F := by
  rw [trueAv,trueAv,← r.observe_left h.truth.ct]
  exact congrArg (fun G => observe L G p) (funext fun _ => mul_left_comm _ _ _)

theorem Valid.true_le (r : Valid L b) (p : Dist S) (h : BTest F) (j : BTest G)
    (hle : ∀ x : ℝ, F x ≤ G x) : trueAv p L F ≤ trueAv p L G :=
  r.observe_le h.truth j.truth p.nn fun _ hv =>
    mul_le_mul_of_nonneg_left (hle _) (total_nn hv)

theorem Valid.true_square (r : Valid L b) (p : Dist S) (h : BTest F) (x : ℝ) :
    trueAv p L (fun y => (F y - x)^2) =
    trueAv p L (fun y => F y ^ 2) - 2*x*trueAv p L F + x^2 := by
  have he : (fun y => (F y - x)^2) = fun y => F y ^ 2 - 2*x*F y + x^2 :=
    funext fun _ => by ring
  have hx := (bt_const (2*x)).mul h
  rw [he,r.true_add p (h.sq.sub hx) (bt_const _),r.true_sub p h.sq hx,
    r.true_left p h,r.true_const]

theorem Valid.true_nonneg (r : Valid L b) (p : Dist S) (h : BTest F) (hn : ∀ x, 0 ≤ F x) :
    0 ≤ trueAv p L F := (r.true_const p 0).symm.trans_le (r.true_le p (bt_const _) h hn)

theorem Valid.true_jensen (r : Valid L b) (p : Dist S) (h : BTest F) :
    (trueAv p L F)^2 ≤ trueAv p L (fun y => F y ^ 2) := by
  have hh := r.true_nonneg p (h.sub (bt_const (trueAv p L F))).sq fun _ => sq_nonneg _
  rw [r.true_square p h] at hh
  linarith

theorem Valid.true_deviation (r : Valid L b) (p : Dist S) (h : BTest F)
    {V : ℝ} (hv : trueAv p L (fun y => F y ^ 2) ≤ (trueAv p L F)^2 + V) :
    trueAv p L (fun y => |F y - trueAv p L F|) ≤ Real.sqrt V := by
  apply Real.le_sqrt_of_sq_le
  have hh := r.true_jensen p (h.sub (bt_const (trueAv p L F))).abs
  simp only [sq_abs] at hh
  rw [r.true_square p h] at hh
  linarith

def logDev (c : ℝ) (u : S → ℝ) := |score u - c * total u|
def err (p : Dist S) (L : Rate S) := observe L (logDev (cost p L)) p

theorem growth_logDev (c : ℝ) : Growth (logDev (S := S) c) :=
  (growth_score.sub (growth_total.left c)).abs

theorem Valid.center_error (r : Valid L b) (p : Dist S) (c : ℝ) :
    err p L ≤ 2 * observe L (logDev c) p := by
  have hh := r.observe_abs (growth_score.sub (growth_total.left c)) (u := p) p.nn
  rw [r.observe_sub growth_score (growth_total.left c),r.observe_left total_ct,
    r.observe_total,total_dist,mul_one] at hh
  change |cost p L - c| ≤ observe L (logDev c) p at hh
  have hl : err p L ≤ observe L (logDev c) p + |cost p L - c| := by
    have hg := (growth_total (S := S)).left |cost p L - c|
    have he := r.observe_le (growth_logDev (cost p L)) ((growth_logDev c).add hg)
      (u := p) p.nn (fun u hu => by
        unfold logDev
        refine (abs_sub_le _ (c * total u) _).trans ?_
        rw [← sub_mul,abs_mul,abs_of_nonneg (total_nn hu),abs_sub_comm c])
    rwa [r.observe_add (growth_logDev c) hg,r.observe_left total_ct,
      r.observe_total,total_dist,mul_one] at he
  linarith

end
end Selection

