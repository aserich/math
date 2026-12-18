module
public import Bethe.ContinuityCuts

@[expose] public section
namespace Bethe.Tree.Ball
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {T S : Tree} {v : T.V} {u : S.V} {a b : Option ℕ}
  {R R' : ℝ → ℝ → Prop} {P : Paint} {r k : ℕ} {W δ ε : ℝ}

variable {A : Finset ℝ} {a₁ a₂ : ℝ}

theorem meas_minima {X I : Type} [MeasurableSpace X] {z : X → ℝ} {f : I → X → ℝ}
    (hz : Measurable z) (hf : ∀ i, Measurable (f i)) (s : Finset I) :
    Measurable (fun x => s.fold min (z x) (fun i => f i x)) := by
  induction s using Finset.induction_on with
  | empty => simpa using hz
  | @insert i s hi ih =>
    simp_rw [fold_insert hi]
    exact (hf i).min ih

/-- Distance from a threshold, capped at one. -/
def margin (A : Finset ℝ) (x : ℝ) := A.fold min 1 (fun t => |x-t|)

theorem margin_meas (A : Finset ℝ) : Measurable (margin A) :=
  meas_minima (z:=fun _ => 1) (f:=fun t x => |x-t|) measurable_const
    (fun _ => (continuous_id.sub continuous_const).abs.measurable) A

theorem margin_nn (A : Finset ℝ) (x : ℝ) : 0 ≤ margin A x :=
  (le_fold_min _).mpr ⟨zero_le_one,fun _ _ => abs_nonneg _⟩

theorem margin_pos (hA : ∀ t ∈ A, t ∉ singular T) (f : T.V → ℝ)
    (h : atoms T f ⊆ singular T) :
    ∀ᵐ v ∂T.μ, 0 < margin A (f v) := by
  have he (t : ↥A) : ∀ᵐ v ∂T.μ, f v ≠ t.val := by
    have hz : T.μ {v | f v = t.val} = 0 := nonpos_iff_eq_zero.mp
      (le_of_not_gt (fun h' => hA _ t.property (h h')))
    simpa [ae_iff] using hz
  filter_upwards [ae_all_iff.mpr he] with v hv
  exact (lt_fold_min _).mpr ⟨one_pos,fun t ht => abs_pos.mpr (sub_ne_zero.mpr (hv ⟨t,ht⟩))⟩

theorem margin_move (hδ : 0 < δ) (h : |a₁-a₂| < δ) : margin A a₁ - δ ≤ margin A a₂ := by
  have hp := (le_fold_min (margin A a₁)).mp (le_refl (margin A a₁))
  refine (le_fold_min _).mpr ⟨(sub_le_self _ hδ.le).trans hp.1,fun t ht => ?_⟩
  linarith only [h,hp.2 t ht,abs_sub_le a₁ a₂ t]

theorem margin_color (h : |a₁-a₂| < δ) (ha : δ < margin A a₁) :
    colored (thresholds A) a₁ a₂ := by
  rw [same_thresholds]
  intro t ht
  have hp := (lt_fold_min δ).mp ha |>.2 t ht
  rcases lt_or_ge a₁ t with h'|h'
  · rw [abs_of_neg (sub_neg.mpr h')] at hp
    exact iff_of_true h' (by linarith only [hp,(abs_lt.mp h).1])
  rw [abs_of_nonneg (sub_nonneg.mpr h')] at hp
  exact iff_of_false (not_lt.mpr h') (by linarith only [hp,(abs_lt.mp h).2])

/-- Minimum margin over the marks in a rooted ball. -/
def space (A : Finset ℝ) (T : Tree) : ℕ → T.V → ℝ
  | 0,v => margin A (T.b v)
  | r+1,v => (T.ports v).fold min (space A T r v)
      (fun i => min (margin A (T.w v i)) (space A T r (T.move v i)))

theorem space_meas (A : Finset ℝ) (T : Tree) (r : ℕ) : Measurable (space A T r) := by
  induction r with
  | zero => exact (margin_meas _).comp T.mb
  | succ r ih =>
    exact meas_select (f:=fun v s => s.fold min (space A T r v)
      (fun i => min (margin A (T.w v i)) (space A T r (T.move v i))))
      (fun s => meas_minima ih (f:=fun i v =>
        min (margin A (T.w v i)) (space A T r (T.move v i)))
        (fun i => ((margin_meas A).comp (T.mw i)).min (ih.comp (T.mm i))) s) T.mp

theorem space_nn (A : Finset ℝ) (T : Tree) (r : ℕ) (v : T.V) : 0 ≤ space A T r v := by
  induction r generalizing v with
  | zero => exact margin_nn _ _
  | succ r ih =>
    exact (le_fold_min _).mpr ⟨ih v,fun _ _ => le_min (margin_nn _ _) (ih _)⟩

theorem space_pos (hA : ∀ t ∈ A, t ∉ singular T) (r : ℕ) :
    ∀ᵐ v ∂T.μ, 0 < space A T r v := by
  induction r with
  | zero => exact margin_pos hA T.b Set.subset_union_left
  | succ r ih =>
    have hw (i : ℕ) := margin_pos hA (fun v => T.w v i)
      (fun t ht => Or.inr (Set.mem_iUnion.mpr ⟨i,ht⟩))
    filter_upwards [ih,T.ae_move ih,ae_all_iff.mpr hw] with v hv h' hw'
    exact (lt_fold_min _).mpr ⟨hv,fun i hi => lt_min (hw' i) (h' i hi)⟩

end
end Bethe.Tree.Ball
