module
public import Cycles.SpinBalls

@[expose] public section
namespace Cycles
noncomputable section
open Real Filter Topology
open scoped Classical

variable {b : ℕ} {δ η : ℝ}

namespace Interaction

def input (a : Interaction b) (y : Fin a.arity → Spin b) (p : ℕ) :=
  if h : p < a.arity then y ⟨p,h⟩ else 0

theorem eval_input (a : Interaction b) (y : Fin a.arity → Spin b) :
    a.eval (a.input y) = a.φ y := by
  unfold eval
  congr 1; funext k; simp [input]

/-- Sup norm comparison of tables of equal arity. -/
def Close (δ : ℝ) (a c : Interaction b) :=
  a.arity = c.arity ∧ ∀ u, |a.eval u - c.eval u| ≤ δ

variable {a c e : Interaction b}

theorem Close.refl (a : Interaction b) (h : 0 ≤ δ) : Close δ a a :=
  ⟨rfl, fun _ => by simpa using h⟩

theorem Close.symm (h : Close δ a c) : Close δ c a :=
  ⟨h.1.symm,fun u => (abs_sub_comm ..).trans_le (h.2 u)⟩

theorem Close.trans (h : Close δ a c) (k : Close η c e) : Close (δ+η) a e :=
  ⟨h.1.trans k.1,fun u => (abs_sub_le _ (c.eval u) _).trans (add_le_add (h.2 u) (k.2 u))⟩

theorem Close.mono (h : Close δ a c) (he : δ ≤ η) : Close η a c :=
  ⟨h.1,fun u => (h.2 u).trans he⟩

end Interaction

namespace System

abbrev bare (G : System b) : Network Unit where
  V := G.V
  A := G.A
  mark _ := ()
  atPort := G.net.atPort

/-- Equality of the rooted ordered incidence structure, with tolerance δ
in every entry of each table in the ball. -/
def NearMarks (r : ℕ) (δ : ℝ) (x y : Root b) :=
  ∃ R, x.graph.bare.Iso y.graph.bare r (x.graph.bare.var x.root) (y.graph.bare.var y.root) R ∧
    ∀ ⦃a c⦄, R (x.graph.bare.fac a) (y.graph.bare.fac c) →
      Interaction.Close δ (x.graph.mark a) (y.graph.mark c)

namespace NearMarks
variable {x y z : Root b} {r : ℕ}

theorem refl (x : Root b) (r : ℕ) (h : 0 ≤ δ) : NearMarks r δ x x := by
  refine ⟨_, Network.Iso.refl .., ?_⟩
  intro a c e
  have he : a = c := Sum.inr.inj e.2
  rw [he]
  exact Interaction.Close.refl _ h

theorem symm (h : NearMarks r δ x y) : NearMarks r δ y x := by
  obtain ⟨R,h,he⟩ := h
  exact ⟨_,h.symm,fun _ _ e => (he e).symm⟩

theorem mono (h : NearMarks r δ x y) (hd : δ ≤ η) : NearMarks r η x y := by
  obtain ⟨R,h,he⟩ := h
  exact ⟨R,h,fun _ _ e => (he e).mono hd⟩

theorem trans (h : NearMarks r δ x y) (k : NearMarks r η y z) :
    NearMarks r (δ+η) x z := by
  obtain ⟨R,h,he⟩ := h
  obtain ⟨Q,k,hq⟩ := k
  refine ⟨_,h.trans k,?_⟩
  rintro a c ⟨m,hm,hm'⟩
  cases m with
  | inr j => exact (he hm).trans (hq hm')
  | inl j => have e := h.kind hm; simp [Network.color,Network.fac] at e

end NearMarks

def Cylinder (r : ℕ) (f : Root b → ℝ) :=
  (∀ x, f x ∈ Set.Icc (0:ℝ) 1) ∧ ∀ ε > (0:ℝ), ∃ δ > (0:ℝ),
    ∀ x y, NearMarks r δ x y → |f x - f y| ≤ ε

/-- Weak local convergence tested at the uniform variable on bounded
uniformly continuous cylinder functions. -/
def Marked (G : ℕ → System b) :=
  ∀ (r : ℕ) (f : Root b → ℝ), Cylinder r f →
    ∃ a, Tendsto (fun j => (G j).sample.avg f) atTop (𝓝 a)

namespace Smooth
variable (r : ℕ) (δ : ℝ) (A : Root b → Prop)

def halo (x : Root b) := ∃ y, A y ∧ NearMarks r δ x y

/-- Unit-height Lipschitz majorant of a cylinder event. -/
def levels (x : Root b) : Set ℝ :=
  {u | u = 0 ∨ ∃ t : ℝ, 0 ≤ t ∧ halo r t A x ∧ u = 1-t/δ}

def bump (x : Root b) := sSup (levels r δ A x)

theorem zero (x : Root b) : 0 ∈ levels r δ A x := Or.inl rfl
theorem bounded (hd : 0 < δ) (x : Root b) : 1 ∈ upperBounds (levels r δ A x) := by
  rintro u (rfl | ⟨t,ht,_,rfl⟩)
  · exact zero_le_one
  · exact sub_le_self _ (div_nonneg ht hd.le)

theorem range (hd : 0 < δ) (x : Root b) : bump r δ A x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_csSup ⟨1,bounded r δ A hd x⟩ (zero r δ A x),
    csSup_le ⟨0,zero r δ A x⟩ (fun _ hu => bounded r δ A hd x hu)⟩

def bit {α : Type*} (P : α → Prop) (x : α) : ℝ := if P x then 1 else 0

theorem bit_bounds {α : Type*} (P : α → Prop) (x : α) : bit P x ∈ Set.Icc (0:ℝ) 1 := by
  unfold bit; split <;> simp

theorem major (hd : 0 < δ) (x : Root b) : bit A x ≤ bump r δ A x := by
  unfold bit
  split
  next h =>
    exact le_csSup ⟨1,bounded r δ A hd x⟩
      (Or.inr ⟨0,le_rfl,⟨x,h,NearMarks.refl x _ le_rfl⟩,by simp⟩)
  next => exact (range r δ A hd x).1

theorem minor (hd : 0 < δ) (x : Root b) : bump r δ A x ≤ bit (halo r δ A) x := by
  unfold bit
  split
  next => exact (range r δ A hd x).2
  next hn =>
    apply csSup_le ⟨0,zero ..⟩
    rintro u (rfl|⟨t,ht,⟨y,hy,h⟩,rfl⟩)
    · exact le_rfl
    · exact sub_nonpos.mpr ((one_le_div hd).mpr (le_of_not_ge fun e => hn ⟨y,hy,h.mono e⟩))

theorem movement (hd : 0 < δ) (hn : 0 ≤ η) {x y : Root b} (h : NearMarks r η x y) :
    bump r δ A x ≤ bump r δ A y + η/δ := by
  apply csSup_le ⟨0,zero ..⟩
  rintro u (rfl|⟨t,ht,⟨z,hz,hx⟩,rfl⟩)
  · exact add_nonneg (range r δ A hd y).1 (div_nonneg hn hd.le)
  · have hm : 1 - (η+t)/δ ≤ bump r δ A y :=
      le_csSup ⟨1,bounded r δ A hd y⟩
        (Or.inr ⟨_,add_nonneg hn ht,⟨z,hz,h.symm.trans hx⟩,rfl⟩)
    rw [add_div] at hm
    linarith

theorem cylinder (hd : 0 < δ) : Cylinder r (bump r δ A) := by
  refine ⟨range _ _ _ hd,?_⟩
  intro ε he
  refine ⟨ε*δ,mul_pos he hd,?_⟩
  intro x y h
  have ha := movement r δ A hd (mul_pos he hd).le h
  have hb := movement r δ A hd (mul_pos he hd).le h.symm
  rw [mul_div_cancel_right₀ _ hd.ne'] at ha hb
  exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩

end Smooth
end System
end
end Cycles
