module
public import Sockets.Displacement

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S Q X : Type} [Fintype Q] {k : ℕ} {a b d δ h C ε η : ℝ} {μ ν : Fin k → Trial Q}
  {U : (Fin k → Trial Q) → X → ℝ}

structure Matched (μ ν : Fin k → Trial Q) (d : ℝ) : Prop where
  nn : 0 ≤ d
  bound : ∀ i (g : Dist Q → ℝ), Continuous g →
    ∀ C ≥ (0:ℝ), (∀ p, |g p| ≤ C) →
      ∀ a ≥ (0:ℝ), ∀ ε > (0:ℝ), (∀ p q, |g p - g q| ≤ ε + a*diff p q) →
        |av (μ i) g - av (ν i) g| ≤ ε + (a+2*C)*d

variable [TopologicalSpace X] [CompactSpace X]

theorem matched_modulus (hc : Continuous (Function.uncurry U)) (he : 0 < ε) :
    ∃ C ≥ (0:ℝ), ∀ {μ ν : Fin k → Trial Q} {d : ℝ}, Matched μ ν d →
      ∀ x, |U μ x - U ν x| ≤ ε + C*d := by
  let Z := (Fin k → Trial Q) × (Fin k → Trial Q) × X
  let Ω := {w : Z × ℝ // Matched w.1.1 w.1.2.1 w.2}
  let G (z : Z) := |U z.1 z.2.2 - U z.2.1 z.2.2| - ε
  have hG : Continuous G :=
    ((hc.comp (continuous_fst.prodMk continuous_snd.snd)).sub
      (hc.comp (continuous_snd.fst.prodMk continuous_snd.snd))).abs.sub continuous_const
  have hh : ∃ C ≥ (0:ℝ), ∀ w : Ω, G w.val.1 ≤ C*w.val.2 := by
    refine compact_modulus (fun w : Ω => w.val.1) (fun w => w.val.2) hG fun x hx => ?_
    have hn : ∃ i, x.1 i ≠ x.2.1 i := by
      by_contra! h
      simp [G,funext h,he.not_ge] at hx
    obtain ⟨i,hi⟩ := hn
    obtain ⟨g,hg,hx'⟩ := separate_av hi
    let H (z : Z) := |av (z.1 i) g - av (z.2.1 i) g|
    have hH : Continuous H :=
      (((av_ct hg).comp ((continuous_apply i).comp continuous_fst)).sub
        ((av_ct hg).comp ((continuous_apply i).comp continuous_snd.fst))).abs
    have hu : 0 < H x / 2 := half_pos hx'
    obtain ⟨b,hb,hb'⟩ := ct_bounded hg
    obtain ⟨a,ha,ha'⟩ := dist_modulus hg hu
    refine ⟨fun z => max (H z - H x/2) 0,(hH.sub continuous_const).max continuous_const,
      fun z => le_max_right _ _,lt_max_of_lt_left (by linarith),a+2*b,by positivity,?_⟩
    intro w
    refine max_le ?_ (mul_nonneg (by positivity) w.property.nn)
    exact sub_le_iff_le_add'.mpr (w.property.bound i g hg b hb hb' a ha (H x/2) hu ha')
  obtain ⟨C,hC,h⟩ := hh
  exact ⟨C,hC,fun {μ ν d} hd x => sub_le_iff_le_add'.mp (h ⟨((μ,ν,x),d),hd⟩)⟩

omit [CompactSpace X] [TopologicalSpace X] in
theorem Matched.trans_bound (hh : Matched μ ν d) (hd : d ≤ a) : Matched μ ν a := by
  refine ⟨hh.nn.trans hd,?_⟩
  intro i g hg C hc h b hb η he ht
  exact (hh.bound i g hg C hc h b hb η he ht).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hd (by positivity)))

end
end Sockets

