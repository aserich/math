module
public import Selection.Tensor

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {E F : Eval X} {d : ℕ} {D : Fin d → Eval X} {g : (Fin d → X) → ℝ}

def partials (E F : Eval X) (s : Finset (Fin d)) (i : Fin d) : Eval X :=
  if i ∈ s then F else E

def diffAt (E F : Eval X) (g : (Fin d → X) → ℝ) (i : Fin d) (u : Fin d → X) :=
  F (fun y => g (Function.update u i y)) - E (fun x => g (Function.update u i x))

omit [TopologicalSpace X] in
theorem partials_insert {s : Finset (Fin d)} (E F : Eval X) (i : Fin d) :
    partials E F (insert i s) = Function.update (partials E F s) i F := by
  funext j
  by_cases h : j = i
  · simp [h,partials]
  simp [partials,h]

omit [TopologicalSpace X] in
@[simp] theorem partials_empty (E F : Eval X) :
    partials E F (∅ : Finset (Fin d)) = fun _ => E := by ext; simp [partials]

omit [TopologicalSpace X] in
@[simp] theorem partials_all (E F : Eval X) :
    partials E F (univ : Finset (Fin d)) = fun _ => F := by ext; simp [partials]

theorem partials_mean (e : Mean E) (f : Mean F) (s : Finset (Fin d)) (i : Fin d) :
    Mean (partials E F s i) := by
  by_cases h : i ∈ s
  · simpa [partials,h] using f
  simpa [partials,h] using e

theorem diffAt_ct (e : Rules E) (f : Rules F) (hg : Continuous g) (i : Fin d) :
    Continuous (diffAt E F g i) :=
  (f.refresh_ct hg i).sub (e.refresh_ct hg i)

theorem partials_diff (e : Mean E) (f : Mean F) (hg : Continuous g)
    {s : Finset (Fin d)} {i : Fin d} (hi : i ∉ s) :
    tensor (partials E F (insert i s)) g - tensor (partials E F s) g =
      tensor (partials E F s) (diffAt E F g i) := by
  have hh := partials_mean e f s
  have he := tensor_resample hh hg i
  rw [show partials E F s i = E from ite_eq_right hi] at he
  rw [partials_insert,tensor_update hh f hg]
  unfold diffAt
  rw [
    (tensor_mean hh).sub (f.refresh_ct hg i) (e.refresh_ct hg i),he]

theorem partials_lower (e : Mean E) (f : Mean F) (hg : Continuous g) (c : Fin d → ℝ)
    (h : ∀ s : Finset (Fin d), ∀ i ∉ s, c i ≤ tensor (partials E F s) (diffAt E F g i))
    (s : Finset (Fin d)) :
    ∑ i ∈ s, c i ≤ tensor (partials E F s) g - batch E d g := by
  induction s using Finset.induction_on with
  | empty => simp [tensor_same]
  | @insert i s hi ih =>
    rw [sum_insert hi]
    have hh := h s i hi
    rw [← partials_diff e f hg hi] at hh
    linarith

theorem partials_mono (e : Mean E) (f : Mean F) (hg : Continuous g)
    (h : ∀ i u, 0 ≤ diffAt E F g i u) (s : Finset (Fin d)) :
    batch E d g ≤ tensor (partials E F s) g := by
  have hn := partials_lower e f hg (fun _ => 0) (fun t i _ =>
    (tensor_mean (partials_mean e f t)).pos (diffAt_ct e.toRules f.toRules hg i)
      (fun u _ => h i u)) s
  simpa only [sum_const_zero,sub_nonneg] using hn

theorem batch_change (e : Mean E) (f : Mean F) (hg : Continuous g)
    (h : ∀ i u, E (fun x => g (Function.update u i x)) ≤ F (fun x => g (Function.update u i x))) :
    batch E d g ≤ batch F d g := by
  simpa only [partials_all,tensor_same] using partials_mono e f hg
    (fun i u => sub_nonneg.mpr (h i u)) univ

theorem batch_change_bound (e : Mean E) (f : Mean F) (hg : Continuous g)
    {c : ℝ} (h : ∀ i u, E (fun x => g (Function.update u i x)) ≤
      F (fun x => g (Function.update u i x)) + c) :
    batch E d g ≤ batch F d g + (d : ℝ) * c := by
  have hn := partials_lower e f hg (fun _ => -c) (by
    intro t i _
    have ht := tensor_mean (partials_mean e f t)
    rw [← ht.const (-c)]
    apply ht.mono continuous_const (diffAt_ct e.toRules f.toRules hg i)
    intro u
    unfold diffAt
    linarith [h i u]) univ
  simp only [partials_all,tensor_same,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hn
  linarith

/-- All two-slot mixed differences nonnegative imply the product tangent bound. -/
theorem batch_tangent (e : Mean E) (f : Mean F) (hg : Continuous g)
    (h : ∀ i j u, 0 ≤ diffAt E F (diffAt E F g i) j u) :
    ∑ i, batch E d (diffAt E F g i) ≤ batch F d g - batch E d g := by
  simpa only [partials_all,tensor_same] using
    partials_lower e f hg (fun i => batch E d (diffAt E F g i))
      (fun s i _ => partials_mono e f (diffAt_ct e.toRules f.toRules hg i) (h i) s)
      univ

end
end Selection

