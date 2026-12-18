module
public import Optimizers.Jet

@[expose] public section
namespace Selection.Optimizers
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Dist Q}
  {W : (Fin k → Q) → ℝ} {L K : Rate Q} {μ ν : Trial Q} {v : Q → ℝ}
variable {N m : ℕ} {h δ s ε T z r opt : ℝ} {Ψ : Statistic Q}
variable {J : Type} [Fintype J] {V : J → Q → ℝ}

theorem near_box (ha : a < 1) (hb : 1 < b) :
    ∀ᶠ v : Q → ℝ in 𝓝 1, v ∈ box Q a b := by
  change ∀ᶠ v : Q → ℝ in 𝓝 1, ∀ i, v i ∈ Set.Icc a b
  exact eventually_all.mpr fun i => (continuous_apply i).continuousAt
    (Icc_mem_nhds ha hb)

def observeAt (l : List Q) (v : Q → ℝ) (p : Dist Q) :=
  monoTest l p * jet l.length (p.E v)

theorem obs_ct (l : List Q) (hv : v ∈ box Q (1/2) 2) : Continuous (observeAt l v) := by
  apply (mono_ct l).mul
  exact continuous_iff_continuousAt.mpr fun p =>
    (jet_ct l.length ((by norm_num : (0:ℝ) < 1/2).trans_le (p.bounds hv).1)).comp (f := fun q : Dist Q => q.E v)
      (Dist.continuous_E (f:=fun _ => v) continuous_id (fun _ => continuous_const)).continuousAt

section
variable [DecidableEq Q]

def vary (v : Q → ℝ) (j : Q) (s : ℝ) := v + s • (fun i => if i = j then 1 else 0)

omit [Fintype Q] in
theorem vary_ct (v : Q → ℝ) (j : Q) : Continuous (vary v j) :=
  continuous_const.add (continuous_id.smul continuous_const)

omit [Fintype Q] in
@[simp] theorem vary_zero (v : Q → ℝ) (j : Q) : vary v j 0 = v := by
  simp [vary]

theorem dot_vary (p : Dist Q) (v : Q → ℝ) (j : Q) (s : ℝ) :
    p.E (vary v j s) = p.E v + s * p j := by
  unfold vary
  simp only [Pi.add_def,Pi.smul_def,smul_eq_mul,p.add,p.left]
  simp [Dist.E]

theorem point_step (p : Dist Q) (j : Q) (l : List Q) (u : ℝ)
    (hu : vary v j u ∈ box Q (1/2) 2) :
    HasDerivAt (fun s => observeAt l (vary v j s) p)
      (factor l.length * observeAt (j :: l) (vary v j u) p) u := by
  have hp := (show (0:ℝ) < 1/2 by norm_num).trans_le (p.bounds hu).1
  have hd : HasDerivAt (fun s => p.E (vary v j s)) (p j) u := by
    simp only [dot_vary]
    simpa using (((hasDerivAt_id' u).mul_const (p j)).const_add (p.E v))
  have hs := ((jet_deriv l.length hp).comp u hd).const_mul (monoTest l p)
  convert hs using 1
  · rfl
  · rw [observeAt,List.length_cons,show monoTest (j::l) p = p j * monoTest l p by rfl]
    ring

end

end
end Selection.Optimizers
