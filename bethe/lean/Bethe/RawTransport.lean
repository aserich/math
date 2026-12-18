module
public import Bethe.RawSteps

@[expose] public section
namespace Bethe.Net
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c W : ℝ} {a b : Net c W} {i j k p : ℕ}


variable {μ : Measure (Root c W)} {f : Cost c W}

def MeasCost (f : Cost c W) := ∀ i j, Measurable fun a => f a i j

theorem MeasCost.paths (h : MeasCost f) (n : ℕ) :
    Measurable (fun r : Root c W => r.1.paths (f r.1 r.2) n r.2) :=
  meas_select (f:=fun (r : Root c W) i => r.1.paths (f r.1 i) n i)
    (fun i => (mpaths (f:=fun a => f a i) (h i) n i).comp measurable_fst) measurable_snd

/-- Only reversal of one edge; measurable tests may depend on the
entire doubly rooted component. -/
def Reversible (μ : Measure (Root c W)) := ∀ f : Cost c W, MeasCost f → Invariant f →
  (∫⁻ v, ∑ j ∈ v.1.near v.2, f v.1 v.2 j ∂μ) =
  ∫⁻ v, ∑ j ∈ v.1.near v.2, f v.1 j v.2 ∂μ

theorem no_loop (a : Net c W) (i : ℕ) : i ∉ a.near i := by
  intro hi
  have h := a.forest i [i] [] (by simp [Reduced,hi]) trivial (by simp)
  contradiction

theorem Reversible.holding (h : Reversible μ) (hm : MeasCost f) (he : Invariant f) :
    (∫⁻ v, ∑ j ∈ v.1.hood v.2, f v.1 v.2 j ∂μ) =
      ∫⁻ v, ∑ j ∈ v.1.hood v.2, f v.1 j v.2 ∂μ := by
  have hd : Measurable (fun v : Root c W => f v.1 v.2 v.2) :=
    meas_select (f:=fun (v : Root c W) i => f v.1 i i) (fun i => (hm i i).comp measurable_fst)
      measurable_snd
  simp only [hood,sum_insert (no_loop _ _),lintegral_add_left hd,h f hm he]

theorem Reversible.steps (h : Reversible μ) (n : ℕ) (hm : MeasCost f) (he : Invariant f) :
    (∫⁻ v, v.1.paths (f v.1 v.2) n v.2 ∂μ) =
      ∫⁻ v, v.1.paths (fun j => f v.1 j v.2) n v.2 ∂μ := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    let g : Cost c W := fun a i j => a.paths (f a i) n j
    let u : Cost c W := fun a i j => ∑ k ∈ a.hood i, f a k j
    have mg : MeasCost g := fun i j => mpaths (f:=fun a => f a i) (hm i) n j
    have eg : Invariant g := fun E _ hi _ hj => E.paths_eq hj (he E _ hi) n
    have mu : MeasCost u := fun i j => meas_sum (mhood i) (fun k => hm k j)
    have eu : Invariant u := by
      intro a b E i hi j hj
      unfold u
      rw [← E.hood hi,sum_image (E.inj.mono (show (↑(a.hood i) : Set ℕ) ⊆ E.dom
        from fun _ h => E.closed' hi h))]
      exact sum_congr rfl fun k hk => he E k (E.closed' hi hk) j hj
    refine (h.holding mg eg).trans (Eq.trans ?_ ((ih mu eu).trans ?_))
    · refine lintegral_congr fun v => ?_
      unfold g u
      simp only [expand,mul_sum]
      exact (Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)).symm
    exact lintegral_congr fun v => v.1.last_step (fun j => f v.1 j v.2) n _

def compensate (n : ℕ) (f : Cost c W) : Cost c W := fun a i j => f a i j / a.mult n i j

theorem MeasCost.compensate (h : MeasCost f) (n : ℕ) : MeasCost (Net.compensate n f) := by
  intro i j
  simp only [Net.compensate,div_eq_mul_inv]
  exact (h i j).mul (mmult n i j).inv

theorem Invariant.compensate (h : Invariant f) (n : ℕ) : Invariant (Net.compensate n f) := by
  intro a b E i hi j hj
  unfold Net.compensate
  rw [h E _ hi _ hj,E.mult_eq hi hj]

def partialSum (f : Cost c W) (n : ℕ) (r : Root c W) :=
  r.1.paths (compensate n f r.1 r.2) n r.2

theorem partial_eq (f : Cost c W) (n : ℕ) (r : Root c W) : partialSum f n r =
    ∑' j, if r.1.mult n r.2 j = 0 then 0 else f r.1 r.2 j := by
  rw [partialSum,expand]
  refine tsum_congr fun j => ?_
  unfold compensate
  split
  · rename_i e; rw [e,zero_mul]
  · exact ENNReal.mul_div_cancel ‹_› (finite_mult _ _ _ _)

theorem partial_mono (f : Cost c W) : Monotone (partialSum f) := by
  intro n m h r
  rw [partial_eq,partial_eq]
  refine tsum_le_tsum fun j => ?_
  have hle := r.1.mult_mono r.2 j h
  split_ifs with e e' e''
  · exact le_rfl
  · exact bot_le
  · exact (e (le_bot_iff.mp (hle.trans_eq e''))).elim
  · exact le_rfl

theorem connected_symm (h : a.Reach i j) : a.Reach j i := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact .head (a.sym _ _ h) ih

theorem partial_lim (hz : ∀ a i j, ¬ a.Reach i j → f a i j = 0) (r : Root c W) :
    (⨆ n, partialSum f n r) = ∑' j, f r.1 r.2 j := by
  refine le_antisymm (iSup_le fun n => ?_) ?_
  · rw [partial_eq]
    exact tsum_le_tsum fun i => by split <;> simp
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  have he (j : ℕ) : ∀ᶠ n in atTop,
      (if r.1.mult n r.2 j = 0 then 0 else f r.1 r.2 j) = f r.1 r.2 j := by
    by_cases h : r.1.Reach r.2 j
    · exact (mult_pos h).mono fun _ e => ite_eq_right e.ne'
    · simp [hz _ _ _ h]
  obtain ⟨n,hn⟩ := ((eventually_all_finset s).mpr fun j _ => he j).exists
  refine le_trans ?_ (le_iSup (fun n => partialSum f n r) n)
  rw [partial_eq]
  exact (sum_congr rfl hn).symm.trans_le (sum_le_tsum _)

theorem partial_integral (μ : Measure (Root c W)) (hm : MeasCost f)
    (hz : ∀ a i j, ¬ a.Reach i j → f a i j = 0) :
    (∫⁻ v, ∑' j, f v.1 v.2 j ∂μ) = ⨆ n, ∫⁻ v, partialSum f n v ∂μ := by
  refine Eq.trans ?_ (lintegral_iSup (μ:=μ) (fun n => (hm.compensate n).paths n) (partial_mono f))
  exact lintegral_congr fun v => (partial_lim hz v).symm

theorem Reversible.transport (h : Reversible μ) (hm : MeasCost f) (he : Invariant f)
    (hz : ∀ a i j, ¬ a.Reach i j → f a i j = 0) :
    (∫⁻ v, ∑' j, f v.1 v.2 j ∂μ) = ∫⁻ v, ∑' j, f v.1 j v.2 ∂μ := by
  let g : Cost c W := fun a i j => f a j i
  have mg : MeasCost g := fun i j => hm j i
  have zg : ∀ a i j, ¬ a.Reach i j → g a i j = 0 := fun a i j e =>
    hz a _ _ (fun h => e (connected_symm h))
  rw [partial_integral μ hm hz,partial_integral μ mg zg]
  refine iSup_congr fun n => (h.steps n (hm.compensate n) (he.compensate n)).trans ?_
  refine lintegral_congr fun v => congrArg (fun u => v.1.paths u n v.2) ?_
  funext j
  simp only [compensate,g,mult_symm v.1 n j v.2]

def Reversible.law [IsProbabilityMeasure μ] (h : Reversible μ) : Law c W where
  μ := μ
  transport _ hm he hz := h.transport hm he hz

end
end Bethe.Net
