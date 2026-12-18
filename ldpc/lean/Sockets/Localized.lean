module
public import Sockets.SeparateSlots

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S Q Y : Type} {k d m : ℕ} {a b c h A B : ℝ} {w : Fin k → Fin m}
  {i : Fin m} {j : Fin k} {f g : Config Q k → ℝ} {W : Fin m → Config Q k → ℝ}
  {D : Fin m → Rate (Config Q k)} {tag : Fin k → Y}

variable [Fintype Q] [Fintype S] {u : Fin k → Dist Q} {μ : Fin k → Trial Q}

theorem tensor_on {X : Type} {E : Fin m → Eval X} {P : Fin m → X → Prop}
    (h : ∀ i F G, (∀ x, P i x → F x = G x) → E i F = E i G)
    {F G : (Fin m → X) → ℝ} (he : ∀ v, (∀ i, P i (v i)) → F v = G v) :
    tensor E F = tensor E G := by
  induction m with
  | zero => exact he _ (fun i => i.elim0)
  | succ m ih =>
    rw [tensor,tensor]
    apply h
    intro x hx
    apply ih (P := Fin.tail P) (fun i => h i.succ)
    intro v hv
    refine he _ ?_
    intro i
    cases i using Fin.cases with
    | zero => simpa
    | succ i => simpa [Fin.tail] using hv i

namespace Localized

omit [Fintype S] in
theorem shrink_stack (h : Localized w D) (q : S → Fin k → Dist Q) :
    shrink (stack D) (fun s => joint (q s)) =
      stack (fun i => shrink (D i) (fun s => joint (q s))) := by
  funext F
  unfold shrink
  rw [stack_map]
  apply tensor_on (P := Uses w) h
  intro W hw
  exact congrArg F (funext fun s => independent_slots hw (q s) univ)

theorem split_test (h : Localized w D) (u : Fin k → Dist Q) (j : Fin k) :
    testAt (stack D) u j = stack (fun i => testAt (D i) u j) :=
  h.shrink_stack (fun q => Function.update u j (atom q))

theorem split_edge (h : Localized w D) (hb : 1 ≤ b) (hd : ∀ i, Chan (D i) b)
    (u : Fin k → Dist Q) :
    edge (stack D) u = ∑ i, edge (D i) u := by
  let p := joint u
  rw [edge,← gain_shrink (stack D) (joint u) p,h.shrink_stack (fun _ => u)]
  exact gain_scalars hb hd (fun _ => joint u) p

theorem split_H (h : Localized w D) (hb : 1 ≤ b) (hd : ∀ i, Chan (D i) b)
    (μ : Fin k → Trial Q) :
    H (stack D) μ = ∑ i, H (D i) μ := by
  unfold H
  rw [funext (h.split_edge hb hd)]
  exact (inputs_mean μ).sum univ (f := fun i => edge (D i)) fun i _ => edge_ct (hd i).toRegular

omit [Fintype S] in
theorem idle_input (h : Localized w D) (u : Fin k → Dist Q) (hj : i ≠ w j) (v : S → Q) :
    pull (testAt (D i) u j) v = shrink (D i) (fun _ : S => joint u) := by
  funext f
  apply h i
  intro W hw
  exact congrArg f (funext fun s => hw.ignore hj u (v s))

theorem test_shift (h : Localized w D) (hb : 1 ≤ b) (hd : ∀ i, Block (D i) b)
    (u : Fin k → Dist Q) (j : Fin k) (v : S → Q) :
    Offset (pull (testAt (stack D) u j) v) (pull (testAt (D (w j)) u j) v)
      (edge (stack D) u - edge (D (w j)) u) := by
  rw [h.split_edge hb (fun i => (hd i).toChan),h.split_test,pull_stack]
  refine Offset.rest (u := fun i => edge (D i) u) (w j) ?_ hb
    (fun i => ((hd i).slice u j).lift_map v)
  intro i hi
  rw [h.idle_input u hi]
  exact Offset.scalar (hd i) _

theorem shift (h : Localized w D) (hb : 1 ≤ b) (hd : ∀ i, Block (D i) b)
    (μ : Fin k → Trial Q) (j : Fin k) (v : S → Q) :
    Offset (pull (message (stack D) μ j) v) (pull (message (D (w j)) μ j) v)
      (H (stack D) μ - H (D (w j)) μ) := by
  have ha := stack_block hb hd
  have hx := edge_ct ha.toRegular
  have hy := edge_ct (hd (w j)).toRegular
  rw [H,H,← (inputs_mean μ).sub hx hy]
  exact Offset.mixed (U := fun u => pull (testAt (stack D) u j) v)
    (V := fun u => pull (testAt (D (w j)) u j) v)
    (fun u => h.test_shift hb hd u j v) (inputs_mean μ) ha.ge hb
    (fun u => (ha.slice u j).lift_map v) (fun u => ((hd _).slice u j).lift_map v)
    (pull_var (G := fun u => testAt (stack D) u j) v (testAt_var ha.toRegular j))
    (pull_var (G := fun u => testAt (D (w j)) u j) v (testAt_var (hd (w j)).toRegular j))
    (hx.sub hy)

end Localized

end
end Sockets

