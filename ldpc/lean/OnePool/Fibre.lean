module
public import OnePool.Symmetry

@[expose] public section
namespace OnePool
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section

variable {X Y : Type} {k d m n : ℕ} {a b c : ℝ} {D : Fin k → Rate X}
  {L K : Rate X} {g : X → X → X} {C E : X → Prop}

/-- Any input with positive likelihood identifies the support of the
    report. Translating this input to zero gives the common fibre C. -/
def Fibre (g : X → X → X) (C : X → Prop) (v : X → ℝ) :=
  0 ≤ v ∧ ∀ z, v z ≠ 0 → ∀ x, (C x → v (g z x) = v z) ∧ (¬ C x → v (g z x) = 0)

def Identifies (g : X → X → X) (C : X → Prop) (L : Rate X) :=
  ∀ f h, (∀ v, Fibre g C v → f v = h v) → L f = L h

theorem Identifies.comp {D : Rate Y} {p : Y → Y → Y} {A : Y → Prop}
    (hd : Identifies p A D) (u : X → Y) (he : ∀ z x, u (g z x) = p (u z) (u x)) :
    Identifies g (fun x => A (u x)) (pull D u) := by
  intro f h hs
  apply hd
  intro v hv
  refine hs _ ⟨fun x => hv.1 (u x),?_⟩
  intro z hz x
  simp only [Function.comp_apply,he]
  exact hv.2 _ hz _

theorem Identifies.both (hl : Identifies g C L) (hk : Identifies g E K) :
    Identifies g (fun x => C x ∧ E x) (L ⋆ₛ K) := by
  intro f h he
  refine hl _ _ fun v hv => hk _ _ fun u hu => he (v*u) ⟨mul_nonneg hv.1 hu.1,?_⟩
  intro z hz x
  have ha := hv.2 z (left_ne_zero_of_mul hz) x
  have hb := hu.2 z (right_ne_zero_of_mul hz) x
  constructor
  · intro hm
    simp [ha.1 hm.1,hb.1 hm.2]
  intro hn
  by_cases hh : C x
  · simp [hb.2 (fun h => hn ⟨hh,h⟩)]
  simp [ha.2 hh]

theorem identifies_stack {A : Fin k → X → Prop}
    (h : ∀ j, Identifies g (A j) (D j)) :
    Identifies g (fun x => ∀ j, A j x) (stack D) := by
  induction k with
  | zero =>
    rw [stack_nil]
    intro f h he
    exact he 1 ⟨zero_le_one,fun z _ x => ⟨fun _ => rfl,fun hn => (hn fun j => j.elim0).elim⟩⟩
  | succ k ih =>
    rw [stack_next]
    have ht := (h 0).both (ih (A := Fin.tail A) (D := Fin.tail D) fun i => h i.succ)
    simpa only [Fin.forall_fin_succ,Fin.tail] using ht


end
end OnePool
