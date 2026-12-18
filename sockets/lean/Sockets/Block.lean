module
public import Sockets.Near
public import Sockets.Atomic

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S : Type} {L K M N : Rate S} {a b d : ℝ} {u v : S → ℝ}

variable {k : ℕ} {D E : Fin k → Rate S}
variable {I T : Type} {f g : (S → ℝ) → ℝ}

structure Block (L : Rate S) (b : ℝ) : Prop extends Chan L b where
  atom : Atomic L
  ord : ∀ {f g : (S → ℝ) → ℝ}, (∀ u ∈ box S 0 b, f u ≤ g u) → L f ≤ L g

theorem Block.eq (h : Block L b) (he : ∀ u ∈ box S 0 b, f u = g u) : L f = L g :=
  le_antisymm (h.ord fun _ hu => (he _ hu).le) (h.ord fun _ hu => (he _ hu).ge)

theorem Block.pos (h : Block L b) (he : ∀ u ∈ box S 0 b, 0 ≤ f u) : 0 ≤ L f :=
  (h.atom.const 0).symm.trans_le (h.ord he)

theorem Block.wider (h : Block L a) (ha : a ≤ b) : Block L b :=
  ⟨h.grow ha,h.atom,fun he => h.ord fun _ hu => he _ (box_widen ha hu)⟩

theorem Block.drawn [Fintype I] (p : Dist I) {w : I → S → ℝ} (hb : 1 ≤ b)
    (hw : ∀ i, w i ∈ box S 0 b) (h : ∀ i, p.E (fun y => w y i) = 1) :
    Block (draw p w) b :=
  ⟨Chan.of_draw p hb hw h,⟨I,_,p,w,rfl⟩,fun he => p.mono fun _ => he _ (hw _)⟩

theorem blank (hb : 1 ≤ b) : Block (skipObs (S := S)) b :=
  ⟨skip_chan hb,point_atom _,fun h => h _ (fun _ => ⟨zero_le_one,hb⟩)⟩

theorem Block.map (h : Block L b) (v : T → S) : Block (pull L v) b :=
  ⟨h.lift_map v,h.atom.comp _,fun he => h.ord fun _ hu => he _ fun i => hu (v i)⟩

theorem Block.times (h : Block L a) (r : Block K b) : Block (L ⋆ₛ K) (a*b) := by
  refine ⟨h.both r.toChan, (h.atom.jointEval r.atom).comp (fun v => v.1*v.2),?_⟩
  intro f g he
  exact h.ord fun _ hu => r.ord fun _ hv => he _ fun i =>
    ⟨mul_nonneg (hu i).1 (hv i).1,mul_le_mul (hu i).2 (hv i).2 (hv i).1 h.nn⟩

theorem Block.exchange (h : Block L a) (r : Block K b) : L ⋆ₛ K = K ⋆ₛ L := by
  ext f
  unfold together
  rw [h.atom.swap r.atom (fun u v => f (u*v))]
  exact congrArg K (funext fun v => congrArg L (funext fun u => congrArg f (mul_comm u v)))

theorem Block.slide (h : Block L a) (r : Block K b) (M : Rate S) :
    L ⋆ₛ K ⋆ₛ M = K ⋆ₛ L ⋆ₛ M := by
  rw [← together_assoc,h.exchange r,together_assoc]

theorem stack_block (_hb : 1 ≤ b) (h : ∀ i, Block (D i) b) : Block (stack D) (b^k) := by
  induction k with
  | zero => rw [stack_nil,pow_zero];exact blank le_rfl
  | succ k ih =>
    rw [stack_next,pow_succ']
    exact (h 0).times (ih (D := Fin.tail D) fun i => h i.succ)

def pick [Fintype I] (p : Dist I) (V : I → Rate S) : Rate S :=
  fun f => p.E fun i => V i f

theorem pick_block [Fintype I] (p : Dist I) {V : I → Rate S} (hb : 1 ≤ b)
    (h : ∀ i, Block (V i) b) : Block (pick p V) b := by
  have ha : Atomic (pick p V) := Atomic.bind p (U := V) fun i => (h i).atom
  refine ⟨⟨⟨ha.mean.toRegular,hb,?_⟩,ha.mean.unit,?_⟩,ha,fun r =>
    p.mono fun i => (h i).ord r⟩
  · intro f _ hf
    exact p.nonneg fun i => (h i).pos hf
  intro x
  simp only [pick,fun i => (h i).coord x,p.const]

theorem Block.slice [Fintype T] {W : Rate (Config T k)} (l : Block W b)
    (u : Fin k → Dist T) (i : Fin k) : Block (testAt W u i) b :=
  ⟨testAt_chan l.toChan u i,l.atom.comp _,fun he =>
    l.ord fun _ hw => he _ (slice_mem hw u i)⟩

theorem pull_times (L K : Rate S) (α : T → S) :
    pull (L ⋆ₛ K) α = pull L α ⋆ₛ pull K α := rfl

@[simp] theorem pull_blank (α : T → S) : pull skipObs α = skipObs := rfl

@[simp] theorem pull_stack (D : Fin k → Rate S) (α : T → S) :
    pull (stack D) α = stack (fun i => pull (D i) α) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [stack_next,stack_next,pull_times,ih]
    rfl
end
end Sockets

