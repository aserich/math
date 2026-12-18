module
public import Optimizers.Frozen

@[expose] public section
namespace Selection.Optimizers
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Dist Q}
  {W : (Fin k → Q) → ℝ} {L K : Rate Q} {μ ν : Trial Q} {v : Q → ℝ}
variable {N m : ℕ} {h δ s ε T z r opt : ℝ} {Ψ : Statistic Q}
variable {J : Type} [Fintype J] {V : J → Q → ℝ}

/-- A maximizer at small positive exposure can be selected in the limit
    without any uniqueness or differentiability assumption. -/
theorem thin_limit (l : Valid L b) (hw : ∀ i, W i ∈ Set.Icc (0:ℝ) b)
    (ht : 0 ≤ T) (ho : Optimum p W T 0 opt) :
    ∃ μ, Best p W T opt μ ∧ ∀ c : ℝ,
      (∀ s : ℝ, 0 < s → ∀ r : ℝ, Optimum p W T (s • L) r → opt + s*c ≤ r) →
      c ≤ av μ (gain L) := by
  obtain ⟨x,_,hx,hx'⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have he (n : ℕ) :
      ∃ (r : ℝ) (ν : Trial Q), Optimum p W T (x n • L) r ∧
        response p W T (x n • L) ν = ν ∧ value p W T (x n • L) ν = r := by
    obtain ⟨r,h⟩ := optimum_exists (l.scale (hx n).le) hw ht p
    have H := h
    obtain ⟨ν,hf,hg,_⟩ := H
    exact ⟨r,ν,h,hf,hg⟩
  choose r u hu hf hg using he
  obtain ⟨μ,_,σ,hσ,hμ⟩ := isCompact_univ.tendsto_subseq (x:=u) (fun _ => Set.mem_univ _)
  let Z := ℝ × Trial Q
  let G := fun z : Z => max z.1 0 • L
  have v : Varies G :=
    Varies.scale (G:=fun _ : Z => L) l.fixed (continuous_fst.max continuous_const)
  have vc : ∀ z, Valid (G z) b := fun _ => l.scale (le_max_right _ _)
  have hc : Continuous fun z : Z => response p W T (G z) z.2 :=
    response_ct p continuous_const continuous_const continuous_snd @v vc (fun _ => hw) (fun _ => ht)
  have hd : Continuous fun z : Z => value p W T (G z) z.2 :=
    value_ct p continuous_const continuous_const continuous_snd @v vc (fun _ => hw) (fun _ => ht)
  have hseq := (hx'.comp hσ.tendsto_atTop).prodMk_nhds hμ
  have ha := ((hc.tendsto _).comp hseq)
  have hh := ((hd.tendsto _).comp hseq)
  simp only [Function.comp_def,G,max_eq_left (hx _).le,max_self,zero_smul,hf,hg] at ha hh
  have freeze' (i : ℕ) := freeze (l.scale (hx i).le) hw ht ho (hu i) (hf i) (hg i)
  have fixed : response p W T 0 μ = μ := tendsto_nhds_unique ha hμ
  have lower : opt ≤ value p W T 0 μ :=
    ge_of_tendsto hh (Eventually.of_forall fun i => (freeze' (σ i)).1)
  refine ⟨μ,⟨fixed,le_antisymm (ho.le fixed) lower⟩,fun c h => ?_⟩
  apply ge_of_tendsto (((av_ct l.gain_ct).tendsto _).comp hμ)
  refine Eventually.of_forall fun i => ?_
  have hle := (h _ (hx (σ i)) _ (hu _)).trans (freeze' (σ i)).2
  rw [show gain (x (σ i) • L) = fun v => x (σ i) * gain L v from rfl, av_left] at hle
  exact le_of_mul_le_mul_left (le_of_add_le_add_left hle) (hx _)

end
end Selection.Optimizers
