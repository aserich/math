module

public import Capacity.Compile

/-! A bit circuit for all the information coordinates, with routing,
public data and information positions fixed by the code. -/
@[expose] public section
namespace Capacity
noncomputable section

def binary (b : B₂) : Bool := decide (b = 1)
abbrev Index {ι : Type} (m : ι → ℕ) := Σ i,Fin (m i)
def bitsOut {ι U : Type} {m : ι → ℕ} (f : U → Net.Payload m) : Wires U :=
  Set.range fun j : Index m ↦ fun u ↦ binary (f u j.1 j.2)

namespace Net

variable {ι U : Type} (N : Net ι)

def chosen (x : N.Mail ℕ) (i : ι) (j : N.Domain i) : BP.Pair :=
  Sum.elim (fun v ↦ x j.1 i true (v,0))
    (fun p ↦ x j.1 i false ((N.P.split i).symm (p,0))) j.2

theorem chosen_cost (src : Set (U → ℕ)) {n : ℕ} {x : U → N.Mail ℕ} (h : N.Computed src n x)
    (i : ι) (j : N.Domain i) (b : B₂) :
    Formula src n (fun u ↦ N.chosen (x u) i j b) := by
  rcases j with ⟨l,v|p⟩
  · exact h l i true (v,0) b
  exact h l i false ((N.P.split i).symm (p,0)) b

theorem select_decide (x : N.Mail ℕ) (w : N.Sheet) (i : ι) (j : N.Domain i) :
    N.select (N.natDecide x-w) i j =
      BP.hard (N.chosen x i j) - N.select w i j := by
  rcases j with ⟨l,v|p⟩ <;> rfl

variable [Fintype ι] [DecidableEq ι]

namespace Code

variable {N : Net ι} {M : ι → ℕ} (C : N.Code M)

theorem decisions {a b : ℕ} (t : ℕ) (ha : 0 < a) (hb : a*N.P.growth^t < b)
    (L : U → N.Inputs ℕ) (hu : ∀ l v u,L u l v ≤ 2^a)
    {S : Wires U} (hw : ∀ l v,Logic.Ready S b fun u ↦ L u l v) :
    Gates S (Fintype.card (Index M)*Logic.compareCost (N.P.growth^t) b)
      (bitsOut (fun u ↦ C.arithmetic t (L u))) := by
  let src : Set (U → ℕ) := {w | ∃ l v,w = fun u ↦ L u l v}
  have hh (f : U → ℕ) (hf : f ∈ src) : ∀ u,f u ≤ 2^a := by
    obtain ⟨l,v,rfl⟩ := hf
    exact hu l v
  have hr (f : U → ℕ) (hf : f ∈ src) : Logic.Ready S b f := by
    obtain ⟨l,v,rfl⟩ := hf
    exact hw l v
  have hl (l : N.Loc) (v : N.P.Visible) : Formula src 1 (fun u ↦ L u l v) :=
    Formula.input ⟨l,v,rfl⟩
  have h := N.posterior_cost src C.K (N.syndrome C.K C.d) (N.pin C.d) C.side L hl t
  refine Gates.vector (fun j : Index M ↦ fun u ↦ binary (C.arithmetic t (L u) j.1 j.2)) ?_
  rintro ⟨i,k⟩
  let j := (C.gen i).read k
  let post (v : Bool) := binary ((if v then (1:B₂) else 0)-N.select C.d i j)
  let x (u : U) := N.posterior id C.side C.K (N.syndrome C.K C.d) (N.pin C.d) (L u) t
  have he (u : U) :
      binary (C.arithmetic t (L u) i k) =
        post (Decidable.decide (N.chosen (x u) i j 0 < N.chosen (x u) i j 1)) := by
    change binary (N.select (N.natDecide (x u)-C.d) i j) = _
    rw [N.select_decide]
    simp only [post,BP.hard,decide_eq_true_eq]
  dsimp only
  simp_rw [he]
  exact Logic.test (N.chosen_cost src h i j 0) (N.chosen_cost src h i j 1) ha hb hh hr post

end Code
end Net
end
end Capacity

