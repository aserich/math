module
public import Sockets.Destinations

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
  {p q : Dist X} {a b C ε : ℝ}

theorem phi_modulus (b : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Set.Icc (0:ℝ) b, ∀ y ∈ Set.Icc (0:ℝ) b,
      |phi x - phi y| ≤ ε + C * |x-y| := by
  let Z := Set.Icc (0:ℝ) b
  let G := fun z : Z × Z => |phi z.1 - phi z.2| - ε
  let d := fun z : Z × Z => |(z.1:ℝ) - z.2|
  have hG : Continuous G :=
    ((phi_ct.comp (continuous_subtype_val.comp continuous_fst)).sub
      (phi_ct.comp (continuous_subtype_val.comp continuous_snd))).abs.sub continuous_const
  have hd : Continuous d := ((continuous_subtype_val.comp continuous_fst).sub
    (continuous_subtype_val.comp continuous_snd)).abs
  have hh : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, G z ≤ C * d z := by
    refine compact_modulus id d hG fun x hx =>
      ⟨_,hd,fun z => abs_nonneg _,abs_pos.mpr (sub_ne_zero.mpr ?_),1,zero_le_one,fun _ => by simp⟩
    intro h
    simp [G,h,he.not_ge] at hx
  obtain ⟨C,hC,h⟩ := hh
  exact ⟨C,hC,fun x hx y hy => sub_le_iff_le_add'.mp (h (⟨x,hx⟩,⟨y,hy⟩))⟩

theorem gain_modulus (X : Type) [Fintype X] (hb : 1 ≤ b) (he : 0 < ε) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ {L : Rate X}, Block L b → ∀ p q,
      |gain L p - gain L q| ≤ ε + a * diff p q := by
  obtain ⟨c,hc,hh⟩ := phi_modulus b he
  refine ⟨c*b,mul_nonneg hc (zero_le_one.trans hb),?_⟩
  intro L l p q
  unfold gain
  rw [← l.atom.sub]
  refine (l.atom.abs_le _).trans ((l.ord (g := fun _ => ε + c*b*diff p q) ?_).trans_eq
    (l.atom.const _))
  intro v hv
  rw [mul_assoc]
  exact (hh _ (p.bounds hv) _ (q.bounds hv)).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (diff_E p q (box_abs hv)) hc))

theorem av_bound (μ : Trial X) {f : Dist X → ℝ} (hf : Continuous f)
    (h : ∀ x, |f x| ≤ C) : |av μ f| ≤ C :=
  (mean_abs (av_mean μ) hf).trans ((av_mono μ hf.abs continuous_const h).trans_eq (av_const _ _))

theorem av_error (μ : Trial X) {f g h : Dist X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) (he : ∀ x, |f x - g x| ≤ ε + a * h x) :
    |av μ f - av μ g| ≤ ε + a * av μ h := by
  rw [← av_sub μ hf hg]
  refine (mean_abs (av_mean μ) (hf.sub hg)).trans ((av_mono μ (hf.sub hg).abs
    (continuous_const.add (continuous_const.mul hh)) he).trans_eq ?_)
  change av μ (fun x => ε + a*h x) = _
  rw [av_add μ (g := fun x => a*h x) continuous_const (continuous_const.mul hh), av_const,av_left]

theorem E_error (p : Dist X) {f g h : X → ℝ} (he : ∀ x, |f x - g x| ≤ ε + a * h x) :
    |p.E f - p.E g| ≤ ε + a * p.E h := by
  rw [← p.sub]
  exact (p.abs_le _).trans ((p.mono he).trans_eq (by rw [p.add,p.const,p.left]))

end
end Sockets

