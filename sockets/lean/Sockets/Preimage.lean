module
public import Sockets.Mixture

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S Q Y : Type} {n k m d N j l : ℕ} {a b C c t δ ε : ℝ}
  {tag : Fin k → Y} {i u : Fin k} {r z : Fin n} {D E : Fin k → Rate Q}
variable [Fintype S] {M : Model S Q k} {A A' : Sheet Q k n} {e σ τ : Design n tag}
  {K L : Rate (Config S n)} {p : Dist S} {q : Dist (Config S n)}
variable [DecidableEq Y]
variable [NeZero n]

def randomSlot (n : ℕ) [NeZero n] (tag : Fin k → Y) (i : Fin k) :=
  (uni n).prod (routes tag i)

theorem randomSlot_eq (n : ℕ) [NeZero n] (tag : Fin k → Y) (i : Fin k) :
    randomSlot n tag i = target tag univ_nonempty i := by
  rw [target,lottery_full]
  rfl

theorem randomSlot_E (n : ℕ) [NeZero n] (tag : Fin k → Y) (i : Fin k) (f : Wire n k → ℝ) :
    (randomSlot n tag i).E f = (uni n).E fun r => (routes tag i).E fun j => f (r,j) :=
  Dist.prod_E _ _ _

theorem randomSlot_move (e : Design n tag) (i : Fin k) :
    (randomSlot n tag i).image e.val = randomSlot n tag i := by
  apply Selection.Dist.ext
  intro x
  rw [map_perm_at]
  change randomSlot n tag i (e⁻¹.val x) = _
  have hu (z : Fin n) : uni n z = (n:ℝ)⁻¹ := by
    change (Fintype.card (Fin n):ℝ)⁻¹ = _
    rw [Fintype.card_fin]
  simp only [randomSlot,Dist.prod_apply,hu,routes_at,wire_tag]

theorem randomSlot_row (tag : Fin k → Y) (i : Fin k) (r : Fin n) :
    (randomSlot n tag i).E (fun x => if x.1 = r then 1 else 0) = (n:ℝ)⁻¹ := by
  rw [randomSlot_E]
  change (Dist.uniform (Fin n)).E (fun j => (routes tag i).E (fun _ => if j=r then 1 else 0)) = _
  simp [Dist.const,Dist.uniform_E]

theorem randomSlot_tag {x : Wire n k} (h : randomSlot n tag i x ≠ 0) :
    tag x.2 = tag i :=
  routes_support (right_ne_zero_of_mul h)

/-- The incoming sockets at a prescribed variable can be replaced
    by independent samples, at a uniform cost. -/
theorem preimage_cost (tag : Fin k → Y) (r : Fin n)
    (hc : 0 ≤ C) (f : (Fin k → Wire n k) → ℝ) (hf : ∀ w, |f w| ≤ C) :
    |(wireLaw n tag).E (fun e => f (fun i => e⁻¹.val (r,i))) -
      (joint (randomSlot n tag)).E f| ≤ 2*C * (k * (k * (n:ℝ)⁻¹)) := by
  let s := fun i : Fin k => (r,i)
  have hs : Function.Injective s := fun i j h => congrArg Prod.snd h
  have hh := free_draw (tag := tag) (univ_nonempty (α := Fin n)) hs
    (fun _ => mem_univ _) hc (fun _ w => f w) (fun _ => hf) (fun _ _ _ _ => rfl)
  have he (e : Design n tag) :
      (joint (randomSlot n tag)).E (fun w => f (e.val ∘ w)) = (joint (randomSlot n tag)).E f := by
    refine (joint_transform_E (randomSlot n tag) (fun _ => e.val) f).trans ?_
    simp only [randomSlot_move]
  simp only [card_univ,Fintype.card_fin,← randomSlot_eq,s,he,Dist.const] at hh
  rw [mean_inv (fun e : Design n tag => f (fun i => e.val (r,i)))]
  exact hh

end
end Sockets

