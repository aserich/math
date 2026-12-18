module
public import Selection.CompactBound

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

abbrev State (Q : Type) [Fintype Q] := Trial Q × Dist Q
abbrev Statistic (Q : Type) [Fintype Q] := State Q → ℝ

variable [NeZero n]

def changeSize (q : Dist (Config Q n)) (x : Dist (Config Q (n+1))) (y : Dist Q) :=
  1/((n:ℝ)+1) + delta (marg x 0) y +
    (uni n).E (fun i => delta (marg x i.succ) (marg q i))

theorem changeSize_nn (q : Dist (Config Q n)) (x : Dist (Config Q (n+1))) (y : Dist Q) :
    0 ≤ changeSize q x y :=
  add_nonneg (add_nonneg (by positivity) (delta_nn _ _))
    (Dist.nonneg _ fun _ => delta_nn _ _)

theorem changeSize_fresh (q : Dist (Config Q n)) (x : Dist (Config Q (n+1))) (y : Dist Q) :
    delta (marg x 0) y ≤ changeSize q x y :=
  (le_add_of_nonneg_left (by positivity : 0 ≤ 1/((n:ℝ)+1))).trans
    (le_add_of_nonneg_right (Dist.nonneg _ fun _ => delta_nn _ _))

theorem emp_old (x : Dist (Config Q (n+1))) (hg : Continuous g) :
    av (empirical x) g = g (marg x 0) / ((n:ℝ)+1) +
      ratio n * (uni n).E (fun i => g (marg x i.succ)) := by
  rw [empirical_test x hg,Dist.uniform_E,Fintype.card_fin,Nat.cast_succ,Fin.sum_univ_succ,
    add_div,Dist.uniform_E,Fintype.card_fin,ratio]
  have hn := cast_pos n
  field_simp

theorem emp_one (x : Dist (Config Q (n+1))) (hg : Continuous g) (hb : ∀ p, |g p| ≤ C) :
    |av (empirical x) g - (uni n).E (fun i => g (marg x i.succ))| ≤ 2*C * (1/((n:ℝ)+1)) := by
  let m := (uni n).E (fun i => g (marg x i.succ))
  have hm : |m| ≤ C := Dist.abs_bound _ fun _ => hb _
  rw [emp_old x hg,ratio_eq]
  change |g (marg x 0) / ((n:ℝ)+1) + (1 - 1/((n:ℝ)+1)) * m - m| ≤ _
  rw [show g (marg x 0) / ((n:ℝ)+1) + (1-1/((n:ℝ)+1))*m - m =
    (g (marg x 0)-m) * (1/((n:ℝ)+1)) by ring,abs_mul,abs_of_pos (by positivity : 0 < 1/((n:ℝ)+1))]
  exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (by linarith [hb (marg x 0)])) (by positivity)

omit [NeZero n] in
theorem emp_change (hg : Continuous g) (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) [NeZero n] (q : Dist (Config Q n))
      (x : Dist (Config Q (n+1))) (y : Dist Q),
    |av (empirical x) g - av (empirical q) g| ≤ ε + C * changeSize q x y := by
  obtain ⟨B,hB,hb⟩ := ct_bounded hg
  obtain ⟨D,hD,hd⟩ := dist_modulus hg he
  refine ⟨2*B+D,by positivity,?_⟩
  intro n _ q x y
  let m := (uni n).E (fun i => g (marg x i.succ))
  let d := (uni n).E (fun i => delta (marg x i.succ) (marg q i))
  have hn : 0 ≤ d := Dist.nonneg _ fun _ => delta_nn _ _
  have hx : |m - av (empirical q) g| ≤ ε + D*d := by
    unfold m d
    rw [empirical_test q hg,← Dist.sub]
    refine ((uni n).abs_le (fun i => g (marg x i.succ) - g (marg q i))).trans
      (((uni n).mono (fun i => hd (marg x i.succ) (marg q i))).trans ?_)
    rw [Dist.add,Dist.const,Dist.left]
  have hp := emp_one x hg hb
  have hd1 : d ≤ changeSize q x y :=
    le_add_of_nonneg_left (add_nonneg (by positivity) (delta_nn _ _))
  have hd2 : 1/((n:ℝ)+1) ≤ changeSize q x y :=
    (le_add_of_nonneg_right (delta_nn (marg x 0) y)).trans (le_add_of_nonneg_right hn)
  refine (abs_sub_le _ m _).trans ?_
  change |av (empirical x) g - m| ≤ _ at hp
  linarith [mul_le_mul_of_nonneg_left hd1 hD,mul_le_mul_of_nonneg_left hd2 hB]

structure Comparison (Q : Type) [Fintype Q] where
  size : ℕ
  nz : NeZero size
  before : Dist (Config Q size)
  after : Dist (Config Q (size+1))
  label : Dist Q

namespace Comparison
variable (w : Comparison Q)
def distance := let : NeZero w.size := w.nz; changeSize w.before w.after w.label
def states : State Q × State Q :=
  let : NeZero w.size := w.nz
  ((empirical w.after,marg w.after 0),(empirical w.before,w.label))
end Comparison

theorem separate_av {μ ν : Trial Q} (h : μ ≠ ν) :
    ∃ g : Dist Q → ℝ, Continuous g ∧ 0 < |av μ g - av ν g| := by
  by_contra! h'
  exact h (av_ext fun g hg => sub_eq_zero.mp (abs_nonpos_iff.mp (h' g hg)))

theorem statistic_change {F : Statistic Q} (hf : Continuous F) (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) [NeZero n] (q : Dist (Config Q n))
      (x : Dist (Config Q (n+1))) (y : Dist Q),
      |F (empirical x,marg x 0) - F (empirical q,y)| ≤ ε + C * changeSize q x y := by
  let G := fun z : State Q × State Q => |F z.1 - F z.2| - ε
  have hG : Continuous G := ((hf.comp continuous_fst).sub (hf.comp continuous_snd)).abs.sub continuous_const
  suffices hh : ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Comparison Q, G w.states ≤ C * w.distance by
    obtain ⟨C,hC,h⟩ := hh
    exact ⟨C,hC,fun n nz q x y => sub_le_iff_le_add'.mp (h ⟨n,nz,q,x,y⟩)⟩
  refine compact_modulus Comparison.states Comparison.distance hG ?_
  rintro ⟨⟨μ,p⟩,⟨ν,r⟩⟩ hx
  by_cases hu : μ = ν
  · have hp : p ≠ r := by
      intro hp
      simp only [G,hu,hp,sub_self,abs_zero] at hx
      linarith
    refine ⟨fun z => delta z.1.2 z.2.2,delta_ct.comp
      ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)),
      fun _ => delta_nn _ _,delta_pos hp,1,zero_le_one,fun w => ?_⟩
    rw [one_mul]
    let : NeZero w.size := w.nz
    exact changeSize_fresh w.before w.after w.label
  obtain ⟨g,hg,hp⟩ := separate_av hu
  let e := |av μ g - av ν g| / 2
  obtain ⟨C,hC,h⟩ := emp_change hg (show 0 < e by unfold e;positivity)
  let A := fun z : State Q × State Q => |av z.1.1 g - av z.2.1 g|
  have hc : Continuous A := (((av_ct hg).comp (continuous_fst.comp continuous_fst)).sub
    ((av_ct hg).comp (continuous_fst.comp continuous_snd))).abs
  refine ⟨fun z => max (A z - e) 0,(hc.sub continuous_const).max continuous_const,
    fun _ => le_max_right _ _,lt_of_lt_of_le ?_ (le_max_left _ _),C,hC,fun w => ?_⟩
  · unfold A e
    dsimp only
    linarith
  let : NeZero w.size := w.nz
  exact max_le (sub_le_iff_le_add'.mpr (h w.size w.before w.after w.label))
    (mul_nonneg hC (changeSize_nn _ _ _))

end
end Selection

