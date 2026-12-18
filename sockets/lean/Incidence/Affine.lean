module
public import Incidence.CodedBits
public import Erasure.Local

@[expose] public section
open Sockets Selection OnePool Finset Filter Real Topology
noncomputable section
namespace Codes.Affine


abbrev Diff (X : Type) := X → X → X → X

def Flat {X : Type} (s : Diff X) (v : X → ℝ) :=
  0 ≤ v ∧ ∀ x y, v x ≠ 0 → v y ≠ 0 → ∀ z, v (s x y z) = v z

def Aff {X : Type} (s : Diff X) (L : Rate X) :=
  ∀ f g, (∀ v, Flat s v → f v = g v) → L f = L g

def vec {X : Type} (s : Diff X) (n : ℕ) : Diff (Config X n) :=
  fun x y z i => s (x i) (y i) (z i)
def tri : Diff Bool := fun x y z => x ^^ y ^^ z

variable {X Y : Type} {s : Diff X} {r : Diff Y} {L K : Rate X} {k d m n : ℕ}

theorem null_obs (s : Diff X) : Aff s skipObs :=
  fun _ _ he => he 1 ⟨zero_le_one,fun _ _ _ _ _ => rfl⟩

theorem Aff.times (hl : Aff s L) (hk : Aff s K) : Aff s (L ⋆ₛ K) := by
  intro f g he
  refine hl _ _ fun v hv => hk _ _ fun w hw => he (v*w) ⟨mul_nonneg hv.1 hw.1,?_⟩
  intro x y hx hy z
  exact congrArg₂ (· * ·)
    (hv.2 x y (left_ne_zero_of_mul hx) (left_ne_zero_of_mul hy) z)
    (hw.2 x y (right_ne_zero_of_mul hx) (right_ne_zero_of_mul hy) z)

theorem product {D : Fin k → Rate X} (hd : ∀ i, Aff s (D i)) : Aff s (stack D) := by
  induction k with
  | zero => rw [stack_nil]; exact null_obs s
  | succ k ih =>
    rw [stack_next]
    exact (hd 0).times (ih (D:=Fin.tail D) fun i => hd i.succ)

theorem Aff.comp (h : Aff s L) (u : Y → X) (hu : ∀ x y z, u (r x y z) = s (u x) (u y) (u z)) :
    Aff r (pull L u) := by
  intro f g he
  apply h
  intro v hv
  refine he _ ⟨fun x => hv.1 (u x),?_⟩
  intro x y hx hy z
  change v (u _) = _
  rw [hu]
  exact hv.2 _ _ hx hy _

theorem parallel {D : Fin k → Rate X} (hd : ∀ i, Aff s (D i)) :
    Aff (vec s k) (testRow D) :=
  product (fun i => (hd i).comp (r:=vec s k) (fun v : Config X k => v i) (fun _ _ _ => rfl))

theorem erase {x : ℝ} (h : x ∈ Erasure.Probability) : Aff tri (localTest (Erasure.bec h)) := by
  intro f g he
  unfold localTest draw
  refine (Selection.Dist.uniform (Option Bool)).eq fun y => he _ ⟨?_,?_⟩
  · intro j
    exact mul_nonneg (by positivity) ((Erasure.bec h j).nn _)
  intro i j hi hj z
  by_cases hu : i = j
  · subst j; simp [tri]
  cases y with
  | none => simp [Erasure.bec_eval]
  | some b =>
    by_cases h1 : b = i
    · exact (hj (by simp [Erasure.bec_eval,h1,hu])).elim
    exact (hi (by simp [Erasure.bec_eval,h1])).elim

theorem parity (I : Finset (Fin k)) : Aff (vec tri k) (hard I) := by
  intro f g he
  rw [hard_apply,hard_apply]
  refine fair.eq fun y => he _ ?_
  have hb (x) : |bit y * wordSign I x| = 1 := by rw [abs_mul,abs_bit,abs_sign,mul_one]
  have hs (x) (hx : 1 + bit y * wordSign I x ≠ 0) : bit y * wordSign I x = 1 :=
    (two_values _ (hb x)).resolve_right fun h => hx (by rw [h];ring)
  refine ⟨fun x => ?_,fun x z hx hz u => ?_⟩
  · change 0 ≤ 1 + bit y * wordSign I x
    linarith [(abs_le.mp (hb x).le).1]
  have hd : wordSign I x * wordSign I z = 1 := by
    have hu := congrArg₂ (· * ·) (hs x hx) (hs z hz)
    rw [mul_mul_mul_comm] at hu
    simpa [show bit y * bit y = 1 by cases y <;> norm_num [bit]] using hu
  change 1 + bit y * wordSign I (addWord (addWord x z) u) = _
  rw [additive,additive,hd,one_mul]

theorem reveal [Fintype X] [Nonempty X] (hr : ∀ x z, s x x z = z) :
    Aff s (expose X) := by
  classical
  intro f g he
  refine (Selection.Dist.uniform X).eq fun a => he _ ⟨?_,?_⟩
  · exact smul_nonneg (by positivity) (Selection.atom a).nn
  intro x y hx hy z
  have ha (u) (h : ((Fintype.card X:ℝ) • ⇑(Selection.atom a)) u ≠ 0) : a = u := by
    by_contra h'
    exact h (by simp [atom_apply,h'])
  rw [← ha x hx,← ha y hy,hr]


abbrev channel (p : Fin d → Erasure.Probability) (i : Fin d) :=
  localTest (Erasure.bec (p i).property)

theorem pinned [NeZero n] [DecidableEq Y] (v : Fin k → Fin d) (w : Fin k → Fin m)
    (tag : Fin k → Y) (p : Fin d → Erasure.Probability)
    (I : Finset (Fin n)) (e : Design n tag) (j : ℕ) :
    Aff (vec (vec tri d) n) (pinsAt (network (MET.graph v w tag (channel p)).model
      (cold Bool k I) e) j) := by
  let M := (MET.graph v w tag (channel p)).model
  have hc : Aff (vec tri d) M.localObs := parallel fun i => erase (p i).property
  have hf : Aff (vec tri k) M.factor := product fun r => parity (atCheck w r)
  have ho : Aff (vec (vec tri d) n) (stack (observed M)) :=
    parallel (D:=fun _ => M.localObs) fun _ => hc
  have hh (i : Fin n) : Aff (vec (vec tri d) n) (atRow M (cold Bool k I) e i) := by
    have hh' : Aff (vec tri k) (rowChannel M.factor (cold Bool k I i)) := by
      unfold cold
      split
      · exact hf
      exact null_obs _
    exact hh'.comp (readRow M e i) (fun _ _ _ => rfl)
  have hr : Aff (vec tri d) (expose (Config Bool d)) :=
    reveal fun x z => funext fun i => by simp [vec,tri]
  have hs : Aff (vec (vec tri d) n) (disclosure (Config Bool d) n) := by
    intro f g he
    unfold disclosure pick
    refine (uni n).eq fun i => ?_
    exact hr.comp (r:=vec (vec tri d) n) (fun x => x i) (fun _ _ _ => rfl) f g he
  exact (ho.times (product hh)).times (product (D:=fun _ : Fin j => _) (fun _ => hs))

end Codes.Affine
