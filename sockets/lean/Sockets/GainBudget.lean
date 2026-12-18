module
public import Sockets.Deviation

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S : Type} {L K M N : Rate S} {a b d : ℝ} {u v : S → ℝ}

variable {k : ℕ} {D E : Fin k → Rate S}
variable {I T : Type} {f g : (S → ℝ) → ℝ}

variable [Fintype S] {p q : Dist S} {c C : ℝ}

variable {U V : I → Rate S} {μ ν : Trial S} {m l : ℕ}

variable [Fintype I] {w : Dist I} {P : Rate S}

theorem prize_range (p : Dist S) (L : Rate S) (r : Block K b)
    (hc : ∀ x ∈ Set.Icc 0 b, phi x ≤ C) : prize p L K ∈ Set.Icc 0 C :=
  ⟨(av_mean _).pos r.gain_ct (fun q _ => r.gain_nn q),
    (av_mono _ r.gain_ct continuous_const (r.gain_le hc)).trans_eq (av_const _ _)⟩

theorem prize_repeat (p : Dist S) (r : Block L a) (s : Block K b) (h : Block P d)
    (ho : Dominated K P) (m : ℕ) :
    m * prize p L K ≤ prize p L (copies K m) ∧
    prize p L (copies K m) ≤ m * prize p (L ⋆ₛ copies P m) K := by
  have hm := s.repeatN m
  have hx := (ho.copies s h m).before hm (h.repeatN m) r p (gain K) s.gain_convex
  unfold prize
  constructor
  · rw [← av_left]
    exact av_mono _ (continuous_const.mul s.gain_ct) hm.gain_ct fun q => (s.copy_gain m q).1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hx (by positivity))
  rw [r.tower hm.toChan p s.gain_ct,← av_left]
  exact av_mono _ hm.gain_ct (continuous_const.mul ((av_ct s.gain_ct).comp hm.out_ct))
    fun q => (s.copy_gain m q).2

def fluct (w : Dist I) (p : Dist S) (U V : I → Rate S) :=
  innerError w p U V (meanPrize w p U V)

def varCost (w : Dist I) (p : Dist S) (U : I → Rate S) :=
  spread (planted p (pick w U)) (evidence p)

theorem fluct_le (w : Dist I) (p : Dist S) (r : ∀ i, Block (U i) a) (s : ∀ i, Block (V i) b)
    (h : Block P d) (ho : ∀ i, Dominated (V i) P) (m : ℕ)
    (hx : varCost w p U ≤ C) (hy : varCost w p (fun i => U i ⋆ₛ copies (V i) m) ≤ C) :
    m * fluct w p U V ≤ 2*√C + 2*m*
      (meanPrize w p (fun i => U i ⋆ₛ copies P m) V - meanPrize w p U V) := by
  let W i := copies (V i) m
  let Y i := U i ⋆ₛ copies P m
  let c := meanPrize w p U V
  let e := meanPrize w p U W
  have hv := innerError_le w r (V := W) (fun i => (s i).repeatN m) p hx hy
  have ha (i) := prize_repeat p (r i) (s i) h (ho i) m
  have hl : m*c ≤ e := by
    unfold c e meanPrize
    rw [← w.left]
    exact w.mono fun i => (ha i).1
  have hu : e ≤ m * meanPrize w p Y V := by
    unfold e meanPrize
    rw [← w.left]
    exact w.mono fun i => (ha i).2
  have hg := w.mono fun i => adGain_compare (s i) ((s i).repeatN m) p (U i) m
    (fun q => ((s i).copy_gain m q).1) c e
  rw [w.left,w.add,w.const,w.add,w.sub,w.left,abs_of_nonneg (sub_nonneg.mpr hl)] at hg
  change m * fluct w p U V ≤ innerError w p U W e + (e-m*c) + (e-m*c) at hg
  change m * fluct w p U V ≤ 2*√C + 2*m*(meanPrize w p Y V - c)
  change innerError w p U W e ≤ _ at hv
  linarith

def attached (U : I → Rate S) (P : Rate S) (j : ℕ) (i : I) := U i ⋆ₛ copies P j

def concentrationError (C d : ℝ) (N m : ℕ) :=
  (2*√C)/m + 2*((m:ℝ)*d/N)

theorem fluct_grid (w : Dist I) (p : Dist S) (r : ∀ i, Block (U i) a)
    (s : ∀ i, Block (V i) b) (h : Block P d) (ho : ∀ i, Dominated (V i) P)
    {A : ℝ} (ha : ∀ x ∈ Set.Icc 0 b, phi x ≤ A)
    (N m : ℕ) [NeZero N] [NeZero m]
    (hx : ∀ j < N, varCost w p (attached U P j) ≤ C)
    (hy : ∀ j < N, varCost w p (fun i => attached U P j i ⋆ₛ copies (V i) m) ≤ C) :
    grid N (fun j => fluct w p (attached U P j) V) ≤ concentrationError C A N m := by
  let F (j : ℕ) := meanPrize w p (attached U P j) V
  have he (j) (hj : j < N) : (m:ℝ) * fluct w p (attached U P j) V ≤
      2*√C + 2*m*(F (j+m) - F j) := by
    have hh := fluct_le w p (U := attached U P j) (fun i => (r i).times (h.repeatN j))
      s h ho m (hx j hj) (hy j hj)
    have hjm : attached U P (j+m) = fun i => attached U P j i ⋆ₛ copies P m :=
      funext fun i => by rw [attached,attached,copies_add,together_assoc]
    unfold F
    rw [hjm]
    exact hh
  have hv := grid_le he
  rw [grid_left,grid_add,grid_const,grid_left] at hv
  have hF (j) : F j ∈ Set.Icc 0 A := w.bounds fun i => prize_range p _ (s i) ha
  have hg := mul_le_mul_of_nonneg_left (grid_shift_bound N m hF)
    (by positivity : 0 ≤ 2*(m:ℝ))
  apply le_of_mul_le_mul_left _ (cast_pos m)
  rw [concentrationError,mul_add,mul_div_cancel₀ _ (cast_pos m).ne']
  linarith
end
end Sockets

