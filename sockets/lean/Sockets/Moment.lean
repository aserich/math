module
public import Sockets.Atomic

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {X Y I : Type} {E : Eval X} {G : Eval Y} {a b d : ℝ} {f g : X → ℝ}

def spread (E : Eval X) (f : X → ℝ) := E (fun x => f x ^ 2) - (E f)^2

namespace Atomic

theorem square (h : Atomic E) (f : X → ℝ) (x : ℝ) :
    E (fun i => (f i - x)^2) = E (fun i => f i ^ 2) - 2*x*E f + x^2 := by
  obtain ⟨I,_,p,v,rfl⟩ := h
  exact p.square (fun i => f (v i)) x

theorem centered (h : Atomic E) (f : X → ℝ) :
    E (fun i => (f i - E f)^2) = spread E f := by
  rw [h.square,spread];ring

theorem spread_shift (h : Atomic E) (f : X → ℝ) (c : ℝ) :
    spread E (fun x => c + f x) = spread E f := by
  rw [← h.centered,h.add,h.const,← h.centered]
  simp only [add_sub_add_left_eq_sub]

theorem spread_le (h : Atomic E) (f : X → ℝ) (c : ℝ) :
    spread E f ≤ E (fun x => (f x - c)^2) := by
  rw [h.square,spread]
  linarith [sq_nonneg (E f - c)]

theorem positive (h : Atomic E) (he : ∀ i, 0 ≤ f i) : 0 ≤ E f :=
  (h.const 0).symm.trans_le (h.mono he)

theorem dot (h : Atomic E) (f g : X → ℝ) :
    (E (fun x => f x * g x))^2 ≤ E (fun x => f x ^ 2) * E (fun x => g x ^ 2) := by
  have hh (i : X) : 0 ≤ E (fun j => f i^2*g j^2 + g i^2*f j^2 -
      2*(f i*g i)*(f j*g j)) :=
    h.positive (fun j => by linarith [sq_nonneg (f i*g j - g i*f j)])
  have he := h.positive hh
  simp only [h.sub,h.add,h.left,h.right] at he
  linarith

theorem prod_bound (h : Atomic E) (ha : 0 ≤ a) (hf : E (fun x => f x^2) ≤ a^2)
    (g : X → ℝ) : |E (fun x => g x * f x)| ≤ √(E fun x => g x^2) * a := by
  have hb := h.positive (f := fun x => g x^2) (fun _ => sq_nonneg _)
  apply le_of_sq_le_sq _ (mul_nonneg (sqrt_nonneg _) ha)
  rw [sq_abs,mul_pow,Real.sq_sqrt hb]
  exact (h.dot g f).trans (mul_le_mul_of_nonneg_left hf hb)

theorem from_prod (h : Atomic E) (hg : ∀ g : X → ℝ,
    |E (fun x => g x * f x)| ≤ √(E fun x => g x^2) * a) :
    E (fun x => f x^2) ≤ a^2 := by
  have hn := h.positive (f := fun x => f x^2) fun _ => sq_nonneg _
  have hx := hg f
  simp only [← sq,abs_of_nonneg hn] at hx
  nlinarith [sq_nonneg (√(E fun x => f x ^ 2) - a),Real.sq_sqrt hn]

theorem spread_pool (r : Atomic E) (s : Atomic G) (f : X → Y → ℝ) :
    spread E (fun x => G (f x)) ≤ G (fun y => spread E (fun x => f x y)) := by
  have he (x : X) : G (f x) - E (fun i => G (f i)) =
      G (fun y => f x y - E fun i => f i y) := by rw [s.sub,r.swap s f]
  simp only [← r.centered,he]
  rw [s.swap r]
  exact r.mono fun _ => s.jensen _

theorem tensorize (r : Atomic E) (s : Atomic G) (f : X → Y → ℝ) :
    E (fun x => G (fun y => f x y ^ 2)) - (E (fun x => G (f x)))^2 ≤
      E (fun x => spread G (f x)) + G (fun y => spread E fun x => f x y) := by
  refine le_trans ?_ (add_le_add le_rfl (r.spread_pool s f))
  unfold spread
  rw [r.sub]
  linarith

end Atomic
end
end Sockets

