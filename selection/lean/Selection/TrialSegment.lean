module
public import Selection.Variational
public import Selection.BitProduct

/-! First variations of a continuous statistic of independent messages.
An exact continuous divided difference on the closed segment avoids any
interchange of an unbounded quotient and an integral. -/
@[expose] public section
open Real Finset Filter Topology
noncomputable section
namespace Selection
variable {Q : Type} [Fintype Q] {k : ℕ} {μ ν : Trial Q} {p : Dist Q}
  {W : Config Q k → ℝ} {s : ℝ}

def chord (p : Dist Q) (μ ν : Trial Q) (s : ℝ) :=
  mixLaw p (Sparse.SBM.coin (clip01 s)).E (fun b => if b then ν else μ)

theorem chord_eval (p : Dist Q) (μ ν : Trial Q) (s : ℝ)
    {f : Dist Q → ℝ} (hf : Continuous f) :
    av (chord p μ ν s) f = (1-clip01 s)*av μ f + clip01 s*av ν f := by
  rw [chord,av_mixLaw (Dist.E_mean _) p continuous_of_discreteTopology hf]
  simp [Dist.E,Sparse.SBM.coin_apply (clip01_mem s),add_comm]

theorem chord_ct (p : Dist Q) (μ ν : Trial Q) : Continuous (chord p μ ν) := by
  apply law_ct
  intro f hf
  simp only [chord_eval p μ ν _ hf]
  exact ((continuous_const.sub clip01_ct).mul continuous_const).add
    (clip01_ct.mul continuous_const)

theorem chord_zero (p : Dist Q) (μ ν : Trial Q) (h : clip01 s = 0) : chord p μ ν s = μ := by
  apply av_ext
  intro f hf
  rw [chord_eval _ _ _ _ hf,h]
  ring

theorem chord_bary (hm : Bary p μ) (hn : Bary p ν) (s : ℝ) : Bary p (chord p μ ν s) := by
  intro i
  rw [chord_eval _ _ _ _ (Dist.continuous_apply i),hm,hn]; ring

theorem tensor_varies {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    {D : Z → Fin k → Eval X} (h : ∀ i, Varies (fun z => D z i)) :
    Varies (fun z => tensor (D z)) := by
  induction k with
  | zero =>
    exact (point_mean (Fin.elim0 : Fin 0 → X)).fixed
  | succ k ih =>
    have hh : Varies (fun z => tensor (Fin.tail (D z))) :=
      ih (D:=fun z => Fin.tail (D z)) (fun i => h i.succ)
    have pairv : Varies fun z => pair (D z 0) (tensor (Fin.tail (D z))) :=
      Varies.pair (G:=fun z => D z 0) (H:=fun z => tensor (Fin.tail (D z))) (h 0) @hh
    have hu : Varies (fun z => push (pair (D z 0) (tensor (Fin.tail (D z)))) (consWord (X:=X) k)) :=
      Varies.push_map (G:=fun z => pair (D z 0) (tensor (Fin.tail (D z)))) @pairv
        (v:=fun _ : Z => consWord (X:=X) k) ((consWord_ct k).comp continuous_snd)
    exact @hu

def firstVariation (μ ν : Trial Q) (g : (Fin k → Dist Q) → ℝ) :=
  ∑ i, batch (av μ) k (diffAt (av μ) (av ν) g i)

variable {Z : Type} [TopologicalSpace Z] {r : Z → ℝ} {g : Z → (Fin k → Dist Q) → ℝ}

theorem diffAt_joint (μ ν : Trial Q) (hg : Continuous (Function.uncurry g)) (i : Fin k) :
    Continuous (Function.uncurry fun z => diffAt (av μ) (av ν) (g z) i) := by
  have he (ξ : Trial Q) : Continuous (fun z : Z × (Fin k → Dist Q) =>
      av ξ (fun x => g z.1 (Function.update z.2 i x))) := by
    refine (av_mean ξ).vary (f:=fun (z : Z × (Fin k → Dist Q)) x => g z.1 (Function.update z.2 i x)) ?_
    refine hg.comp (f:=fun y : (Z × (Fin k → Dist Q)) × Dist Q => (y.1.1,Function.update y.1.2 i y.2)) ?_
    refine continuous_fst.fst.prodMk (continuous_pi fun j => ?_)
    by_cases h : j = i
    · simp [h,continuous_snd]
    simp only [Function.update_of_ne h]
    exact (continuous_apply j).comp continuous_fst.snd
  exact (he ν).sub (he μ)

/-- A finite telescoping identity, extended continuously to step size zero. -/
theorem tensor_secant (p : Dist Q) (μ ν : Trial Q) (hr : Continuous r)
    (hg : Continuous (Function.uncurry g)) (s : Finset (Fin k)) :
    ∃ D : Z → ℝ, Continuous D ∧ (∀ z,
      tensor (partials (av μ) (av (chord p μ ν (r z))) s) (g z) - batch (av μ) k (g z) =
        clip01 (r z) * D z) ∧ (∀ z, clip01 (r z) = 0 →
          D z = ∑ i ∈ s, batch (av μ) k (diffAt (av μ) (av ν) (g z) i)) := by
  have cg (z) : Continuous (g z) := hg.comp (continuous_const.prodMk continuous_id)
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,continuous_const,by simp [tensor_same],by simp⟩
  | @insert i s hi ih =>
    obtain ⟨D,hD,he,h0⟩ := ih
    let u := fun z => chord p μ ν (r z)
    let T := fun z => partials (av μ) (av (u z)) s
    let B := fun z => tensor (T z) (diffAt (av μ) (av ν) (g z) i)
    have hT : Varies fun z => tensor (T z) := by
      apply tensor_varies (D:=T)
      intro j
      by_cases hj : j ∈ s
      · simp only [T,partials,ite_eq_left hj]
        exact Varies.comp (@varies_av Q _) ((chord_ct _ _ _).comp hr)
      simp only [T,partials,ite_eq_right hj]
      exact (av_mean μ).fixed
    have hc : Continuous B := hT (f:=fun z => diffAt (av μ) (av ν) (g z) i)
      continuous_id (diffAt_joint _ _ hg _)
    refine ⟨fun z => B z + D z,hc.add hD,?_,?_⟩
    · intro z
      have hd : diffAt (av μ) (av (u z)) (g z) i =
          fun v => clip01 (r z) * diffAt (av μ) (av ν) (g z) i v := by
        funext v
        have hu : Continuous (fun x => g z (Function.update v i x)) :=
          (cg z).comp (continuous_const.update i continuous_id)
        unfold diffAt u
        rw [chord_eval _ _ _ _ hu]
        ring
      have hm := partials_diff (av_mean μ) (av_mean (u z)) (cg z) hi
      rw [hd,(tensor_mean (partials_mean (av_mean μ) (av_mean (u z)) s)).left _
        (diffAt_ct (av_mean μ).toRules (av_mean ν).toRules (cg z) i)] at hm
      unfold B T u at *
      linarith only [hm,he z]
    intro z hz
    dsimp only
    rw [h0 z hz,sum_insert hi]
    have ha : T z = fun _ => av μ := by
      funext j
      simp only [T,u,chord_zero p μ ν hz,partials,ite_self]
    unfold B
    rw [ha,tensor_same]

theorem batch_secant (p : Dist Q) (μ ν : Trial Q) (hr : Continuous r)
    (hg : Continuous (Function.uncurry g)) :
    ∃ D : Z → ℝ, Continuous D ∧ (∀ z,
      batch (av (chord p μ ν (r z))) k (g z) - batch (av μ) k (g z) = clip01 (r z) * D z) ∧
      (∀ z, clip01 (r z) = 0 → D z = firstVariation μ ν (g z)) := by
  simpa only [partials_all,tensor_same,firstVariation] using tensor_secant p μ ν hr hg univ

