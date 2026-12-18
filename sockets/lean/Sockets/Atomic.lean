module
public import Sockets.Channel

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {X Y I : Type} {E : Eval X} {G : Eval Y} {a b d : ℝ} {f g : X → ℝ}

/-- A finite average. Unlike a weak integral it can be evaluated on any
    function, including log evidence that is discontinuous at zero. -/
def Atomic (E : Eval X) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (p : Dist I) (u : I → X), E = push p.E u

theorem atoms [Fintype X] (p : Dist X) : Atomic p.E := ⟨X,_,p,id,rfl⟩

theorem Atomic.apply {I : Type} [Fintype I] (p : Dist I) (u : I → X) (f : X → ℝ) :
    push p.E u f = p.E fun i => f (u i) := rfl

theorem point_atom (x : X) : Atomic (point x) := by
  refine ⟨Unit,_,Dist.uniform _,fun _ => x,funext fun f => ?_⟩
  rw [Atomic.apply,Dist.const]
  rfl

namespace Atomic

theorem comp (h : Atomic E) (u : X → Y) : Atomic (push E u) := by
  obtain ⟨I,_,p,v,rfl⟩ := h
  exact ⟨I,_,p,u ∘ v,rfl⟩

theorem bind [Fintype I] (p : Dist I) {U : I → Eval X} (h : ∀ i, Atomic (U i)) :
    Atomic fun f => p.E fun i => U i f := by
  choose J r q w hw using h
  let d : Dist (Sigma J) := ⟨fun z => p z.1 * q z.1 z.2,fun z =>
    mul_nonneg (p.nn _) ((q z.1).nn _),by
    rw [Fintype.sum_sigma]
    refine Eq.trans (sum_congr rfl fun i _ => ?_) p.one
    dsimp only
    rw [← mul_sum,(q i).one,mul_one]⟩
  refine ⟨Sigma J,_,d,fun z => w z.1 z.2,funext fun f => ?_⟩
  have hd (z) : d z = p z.1 * q z.1 z.2 := rfl
  simp only [hw,apply,Dist.E,hd,Fintype.sum_sigma,mul_sum,mul_assoc]

theorem seq (r : Atomic E) {U : X → Eval Y} (h : ∀ i, Atomic (U i)) :
    Atomic fun f => E fun i => U i f := by
  obtain ⟨I,_,p,v,rfl⟩ := r
  exact bind p (U := fun j => U (v j)) fun _ => h _

theorem jointEval (h : Atomic E) (r : Atomic G) : Atomic (pair E G) := by
  obtain ⟨I,_,p,v,rfl⟩ := h
  obtain ⟨J,_,q,w,rfl⟩ := r
  exact ⟨I × J,_,p.prod q,fun z => (v z.1,w z.2),
    funext fun f => (p.prod_E q (fun z => f (v z.1,w z.2))).symm⟩

theorem swap (r : Atomic E) (s : Atomic G) (f : X → Y → ℝ) :
    E (fun i => G (f i)) = G (fun j => E fun i => f i j) := by
  obtain ⟨I,_,p,v,rfl⟩ := r
  obtain ⟨J,_,q,w,rfl⟩ := s
  exact p.swap q (fun i j => f (v i) (w j))

theorem commute [Fintype I] (r : Atomic E) (p : Dist I) (f : X → I → ℝ) :
    E (fun i => p.E (f i)) = p.E (fun j => E fun i => f i j) := r.swap (atoms p) f

theorem add (h : Atomic E) (f g : X → ℝ) :
    E (fun x => f x + g x) = E f + E g := by
  obtain ⟨I,_,p,v,rfl⟩ := h
  exact p.add _ _

theorem sub (h : Atomic E) (f g : X → ℝ) :
    E (fun x => f x - g x) = E f - E g := by
  obtain ⟨I,_,p,v,rfl⟩ := h
  exact p.sub _ _

theorem left (h : Atomic E) (f : X → ℝ) (c : ℝ) :
    E (fun x => c * f x) = c * E f := by
  obtain ⟨I,_,p,v,rfl⟩ := h
  exact p.left _ _

theorem right (h : Atomic E) (f : X → ℝ) (c : ℝ) :
    E (fun x => f x * c) = E f * c := by
  obtain ⟨I,_,p,v,rfl⟩ := h
  exact p.right _ _

theorem sum (h : Atomic E) (s : Finset I) (f : X → I → ℝ) :
    E (fun x => ∑ i ∈ s, f x i) = ∑ i ∈ s, E (fun x => f x i) := by
  obtain ⟨J,_,p,v,rfl⟩ := h
  exact p.sum s (fun j => f (v j))

theorem const (h : Atomic E) (c : ℝ) : E (fun _ => c) = c := by
  obtain ⟨I,_,p,v,rfl⟩ := h
  exact p.const _

theorem mono (h : Atomic E) (he : ∀ x, f x ≤ g x) : E f ≤ E g := by
  obtain ⟨I,_,p,v,rfl⟩ := h
  exact p.mono fun _ => he _

theorem jensen (h : Atomic E) (f : X → ℝ) :
    (E f)^2 ≤ E (fun i => f i^2) := by
  obtain ⟨I,_,p,v,rfl⟩ := h
  exact p.jensen_sq _

theorem abs_le (h : Atomic E) (f : X → ℝ) : |E f| ≤ E (fun x => |f x|) := by
  obtain ⟨I,_,p,v,rfl⟩ := h
  exact p.abs_le _

theorem tiltBy (h : Atomic E) (w : X → ℝ) (hn : ∀ x, 0 ≤ w x) (hu : E w = 1) :
    Atomic fun f => E fun v => w v * f v := by
  obtain ⟨I,_,p,v,rfl⟩ := h
  let q : Dist I := ⟨fun i => p i * w (v i),fun _ => mul_nonneg (p.nn _) (hn _),hu⟩
  refine ⟨I,_,q,v,funext fun f => ?_⟩
  have hq (i) : q i = p i * w (v i) := rfl
  simp only [apply,hq,Dist.E,mul_assoc]
theorem mean [TopologicalSpace X] (h : Atomic E) : Mean E := by
  obtain ⟨I,_,p,v,rfl⟩ := h
  exact draw_mean p v

end Atomic
end
end Sockets

