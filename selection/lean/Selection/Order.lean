module
public import Selection.Convex
public import Selection.Majorant
public import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S : Type} [Fintype S] {p q r : Dist S} {μ ν ξ : Trial S}
  {a b : ℝ} {f g : Dist S → ℝ} {u v : S → ℝ}

/-- Convex order, expressed entirely in terms of tests on the simplex. -/
def Below (μ ν : Trial S) : Prop := ∀ f : Dist S → ℝ, CTest f → av μ f ≤ av ν f

theorem Below.refl (μ : Trial S) : Below μ μ := fun _ _ => le_rfl

theorem Below.trans (h : Below μ ν) (j : Below ν ξ) : Below μ ξ :=
  fun f hf => (h f hf).trans (j f hf)

theorem Below.probe_le (h : Below μ ν) (hv : 0 ≤ v) : probe μ v ≤ probe ν v :=
  h _ (c_ridge hv)

theorem Bary.bottom (h : Bary p μ) : Below (pureLaw p) μ := fun f hf => by
  rw [av_pure]
  exact bary_jensen h hf

theorem below_closed {Z : Type} [TopologicalSpace Z] {g h : Z → Trial S}
    (hg : Continuous g) (hh : Continuous h) : IsClosed {z | Below (g z) (h z)} := by
  simp only [Below,Set.ofPred_forall]
  exact isClosed_iInter fun f => isClosed_iInter fun hf =>
    isClosed_le (f := fun z => av (g z) f) ((av_ct hf.ct).comp hg) ((av_ct hf.ct).comp hh)

/-- Squared Euclidean norm on the simplex. Its mean separates any two
    comparable laws. This proof uses neither a coupling nor a density theorem. -/
def normSq (p : Dist S) := ∑ i, p i ^ 2

theorem c_normSq : CTest (normSq (S := S)) := by
  refine ⟨continuous_finsetSum _ fun i _ => (Dist.continuous_apply i).pow 2,?_⟩
  intro p q r a b ha hb he h
  simp only [normSq,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hi : a * (p i - r i)^2 + b * (q i - r i)^2 =
      a * p i^2 + b * q i^2 - r i^2 := by
    linear_combination r i ^ 2 * he + 2 * r i * h i
  exact sub_nonneg.mp (hi ▸ add_nonneg (mul_nonneg ha (sq_nonneg _)) (mul_nonneg hb (sq_nonneg _)))

/-- For every continuous test, adding a large multiple of the same quadratic
    makes it uniformly close to convex. Take the upper envelope of affine
    planes with slopes 2Cq and heights chosen for contact at q. -/
theorem convex_sandwich (hf : Continuous f) {ε : ℝ} (he : 0 < ε) :
    ∃ (C : ℝ) (g : Dist S → ℝ), 0 ≤ C ∧ CTest g ∧
      ∀ p, f p + C * normSq p ≤ g p ∧ g p ≤ f p + C * normSq p + ε := by
  let d := fun p q : Dist S => ∑ i, (p i - q i)^2
  have hd : Continuous (Function.uncurry d) := continuous_finsetSum _ fun i _ =>
    (((Dist.continuous_apply i).comp continuous_fst).sub
      ((Dist.continuous_apply i).comp continuous_snd)).pow 2
  let G := fun z : Dist S × Dist S => f z.2 - f z.1 - ε
  have hG : Continuous G := ((hf.comp continuous_snd).sub (hf.comp continuous_fst)).sub continuous_const
  have hm : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, G z ≤ C * d z.1 z.2 := by
    refine compact_modulus id (Function.uncurry d) hG fun x hx =>
      ⟨_,hd,fun z => sum_nonneg fun _ _ => sq_nonneg _,?_,1,zero_le_one,fun _ => by simp⟩
    have hn : x.1 ≠ x.2 := by intro h; simp [G,h,he.not_ge] at hx
    obtain ⟨i,hi⟩ := not_forall.mp (mt Dist.ext hn)
    exact (sq_pos_of_ne_zero (sub_ne_zero.mpr hi)).trans_le
      (single_le_sum (f := fun i => (x.1 i-x.2 i)^2) (fun _ _ => sq_nonneg _) (mem_univ i))
  obtain ⟨C,hC,h⟩ := hm
  let L := fun p q => f q + C * (normSq p - d p q)
  let g := fun p => sSup (L p '' Set.univ)
  have hc : Continuous (Function.uncurry L) := (hf.comp continuous_snd).add
    (continuous_const.mul ((c_normSq.ct.comp continuous_fst).sub hd))
  have att (p) : ∃ q, g p = L p q ∧ ∀ r, L p r ≤ g p := by
    obtain ⟨q,_,h1,h2⟩ := isCompact_univ.exists_sSup_image_eq_and_ge
      ⟨p,trivial⟩ (f := L p) (hc.comp (continuous_const.prodMk continuous_id)).continuousOn
    exact ⟨q,h1,fun r => (h2 r trivial).trans_eq h1.symm⟩
  refine ⟨C,g,hC,⟨isCompact_univ.continuous_sSup (f := L) hc,?_⟩,fun p => ?_⟩
  · intro p q r a b ha hb he' hm'
    obtain ⟨z,hz,_⟩ := att r
    obtain ⟨_,_,hp⟩ := att p
    obtain ⟨_,_,hq⟩ := att q
    rw [hz]
    refine le_trans (le_of_eq ?_) (add_le_add (mul_le_mul_of_nonneg_left (hp z) ha)
      (mul_le_mul_of_nonneg_left (hq z) hb))
    have ee : normSq r - d r z = a*(normSq p - d p z) + b*(normSq q - d q z) := by
      simp only [normSq,d,← sum_sub_distrib,mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      linear_combination 2 * z i * hm' i + z i ^ 2 * he'
    dsimp only [L]
    rw [ee]
    linear_combination - f z * he'
  obtain ⟨q,eq,hq⟩ := att p
  refine ⟨by simpa [L,d] using hq p,?_⟩
  have hh : f q - f p - ε ≤ C * d p q := h (p,q)
  rw [eq]
  dsimp only [L]
  linarith

theorem Below.moment_estimate (h : Below μ ν) (hf : Continuous f) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ av μ f - av ν f ≤ ε + C * (av ν normSq - av μ normSq) := by
  obtain ⟨C,g,hC,hg,hb⟩ := convex_sandwich hf he
  have hu : Continuous fun p : Dist S => C * normSq p := continuous_const.mul c_normSq.ct
  have hh := (av_mono μ (hf.add hu) hg.ct (fun p => (hb p).1)).trans
    ((h g hg).trans (av_mono ν hg.ct ((hf.add hu).add continuous_const) (fun p => (hb p).2)))
  change av μ (fun p => f p + C*normSq p) ≤ av ν (fun p => f p + C*normSq p + ε) at hh
  rw [av_add μ hf hu,av_add ν (f := fun p => f p + C*normSq p) (hf.add hu) continuous_const,av_const,av_add ν hf hu,
    av_left,av_left] at hh
  exact ⟨C,hC,by linarith⟩

theorem Below.eq_of_moment (h : Below μ ν) (he : av μ normSq = av ν normSq) : μ = ν := by
  have hh (f : Dist S → ℝ) (hf : Continuous f) : av μ f ≤ av ν f := by
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨C,_,hb⟩ := h.moment_estimate hf hε
    rw [he,sub_self,mul_zero,add_zero] at hb
    linarith
  refine av_ext fun f hf => le_antisymm (hh f hf) ?_
  have hb := hh (fun x => -1 * f x) (continuous_const (y := (-1 : ℝ)) |>.mul hf)
  rw [av_left,av_left] at hb
  linarith

theorem Below.strict (h : Below μ ν) (hne : μ ≠ ν) : av μ normSq < av ν normSq :=
  lt_of_le_of_ne (h _ c_normSq) fun he => hne (h.eq_of_moment he)

theorem Below.antisymm (h : Below μ ν) (j : Below ν μ) : μ = ν :=
  h.eq_of_moment (le_antisymm (h _ c_normSq) (j _ c_normSq))

end
end Selection

