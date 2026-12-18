module
public import Sockets.Channel

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {k : ℕ} {D E : Fin k → Eval X} {g : (Fin k → X) → ℝ}

theorem vary_tensor {G : Z → Fin k → Eval X} (h : ∀ i, Varies fun z => G z i) :
    Varies fun z => tensor (G z) := by
  induction k with
  | zero => exact (point_reg (Fin.elim0 : Fin 0 → X)).fixed
  | succ k ih =>
    have ht : Varies fun z => tensor (Fin.tail (G z)) := ih (G := fun z => Fin.tail (G z)) (fun i => h i.succ)
    have hz : Varies fun z => G z 0 := h 0
    intro A _ a f ha hf
    exact Varies.push_map (G := fun z => pair (G z 0) (tensor (Fin.tail (G z))))
      (v := fun _ => consWord k) (Varies.pair (G := fun z => G z 0)
      (H := fun z => tensor (Fin.tail (G z))) @hz @ht)
      ((consWord_ct k).comp continuous_snd) ha hf

theorem support_tensor (h : ∀ i, Mean (D i)) {T : Fin k → Set X}
    (s : ∀ i, Supports (D i) (T i)) : Supports (tensor D) {u | ∀ i, u i ∈ T i} := by
  induction k with
  | zero => exact point_support (x := Fin.elim0) (fun i => Fin.elim0 i)
  | succ k ih =>
    have ht := @ih (Fin.tail D) (fun i => h i.succ) (Fin.tail T) (fun i => s i.succ)
    apply Supports.push_map (E := pair (D 0) (tensor (Fin.tail D)))
      (Supports.pair (s 0) @ht (tensor_mean (D := Fin.tail D) (fun i => h i.succ)).toRules)
      (consWord_ct k)
    intro x hx i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [consWord,Fin.cons_zero] using hx.1
    simpa only [consWord,Fin.cons_succ] using! hx.2 j

def patch {A : Type} (D E : Fin k → A) (s : Finset (Fin k)) (i : Fin k) :=
  if i ∈ s then E i else D i

section
variable {A : Type} (U V : Fin k → A)

@[simp] theorem patch_empty : patch U V ∅ = U := by ext; simp [patch]
@[simp] theorem patch_all : patch U V univ = V := by ext; simp [patch]

theorem patch_insert (s : Finset (Fin k)) (i : Fin k) :
    patch U V (insert i s) = Function.update (patch U V s) i (V i) := by
  funext j
  by_cases h : j = i
  · simp [h,patch]
  simp [patch,h]

theorem patch_mem {s : Finset (Fin k)} {i : Fin k} (h : i ∉ s) : patch U V s i = U i :=
  ite_eq_right h

theorem patch_lower (g : (Fin k → A) → ℝ) (c : Fin k → ℝ)
    (h : ∀ s : Finset (Fin k), ∀ i ∉ s,
      c i ≤ g (Function.update (patch U V s) i (V i)) - g (patch U V s)) (s : Finset (Fin k)) :
    ∑ i ∈ s, c i ≤ g (patch U V s) - g U := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,patch_insert]
    linarith [h s i hi]
end

theorem patch_mean (h : ∀ i, Mean (D i)) (r : ∀ i, Mean (E i)) (s : Finset (Fin k))
    (i : Fin k) : Mean (patch D E s i) := by
  unfold patch
  split
  · exact r i
  exact h i

theorem patch_diff (h : ∀ i, Mean (D i)) (r : ∀ i, Mean (E i)) (hg : Continuous g)
    {s : Finset (Fin k)} {i : Fin k} (hi : i ∉ s) :
    tensor (Function.update (patch D E s) i (E i)) g - tensor (patch D E s) g =
      tensor (patch D E s) (diffAt (D i) (E i) g i) := by
  have hh := patch_mean h r s
  have he := tensor_resample hh hg i
  rw [patch_mem D E hi] at he
  rw [tensor_update hh (r i) hg]
  unfold diffAt
  rw [(tensor_mean hh).sub ((r i).refresh_ct hg i) ((h i).refresh_ct hg i),he]

theorem tensor_lower (h : ∀ i, Mean (D i)) (r : ∀ i, Mean (E i)) (hg : Continuous g)
    (c : Fin k → ℝ) (hc : ∀ s : Finset (Fin k), ∀ i ∉ s,
      c i ≤ tensor (patch D E s) (diffAt (D i) (E i) g i)) (s : Finset (Fin k)) :
    ∑ i ∈ s, c i ≤ tensor (patch D E s) g - tensor D g :=
  patch_lower D E (fun d => tensor d g) c (fun t i hi => by
    rw [patch_diff h r hg hi];exact hc t i hi) s

theorem tensor_partial (h : ∀ i, Mean (D i)) (r : ∀ i, Mean (E i)) (hg : Continuous g)
    (hx : ∀ i u, 0 ≤ diffAt (D i) (E i) g i u) (s : Finset (Fin k)) :
    tensor D g ≤ tensor (patch D E s) g := by
  have hn := tensor_lower h r hg (fun _ => 0) (fun t i _ =>
    (tensor_mean (patch_mean h r t)).pos (diffAt_ct (h i).toRules (r i).toRules hg i)
      (fun u _ => hx i u)) s
  simpa only [sum_const_zero,sub_nonneg] using hn

theorem tensor_le (h : ∀ i, Mean (D i)) (r : ∀ i, Mean (E i)) (hg : Continuous g)
    (hx : ∀ i u, D i (fun x => g (Function.update u i x)) ≤
      E i (fun x => g (Function.update u i x))) :
    tensor D g ≤ tensor E g := by
  simpa only [patch_all] using tensor_partial h r hg (fun i u => sub_nonneg.mpr (hx i u)) univ

theorem tensor_tangent (h : ∀ i, Mean (D i)) (r : ∀ i, Mean (E i)) (hg : Continuous g)
    (hx : ∀ i j u, 0 ≤ diffAt (D j) (E j) (diffAt (D i) (E i) g i) j u) :
    ∑ i, tensor D (diffAt (D i) (E i) g i) ≤ tensor E g - tensor D g := by
  simpa only [patch_all] using
    tensor_lower h r hg (fun i => tensor D (diffAt (D i) (E i) g i))
      (fun s i _ => tensor_partial h r (diffAt_ct (h i).toRules (r i).toRules hg i) (hx i) s)
      univ
end
end Sockets

