module
public import ModuleSAT.Intersect

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Finite G] [Finite F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}

def future (ν : Law G) (U : AddSubgroup G) := ν.E fun V => hsize (U ⊓ V)

/-- Bounded differences uniformly after independent extra equations. -/
def Spread (μ : Law G) (b : ℝ) :=
  ∀ ν : Law G, μ.E (fun U => future ν U ^ 2) ≤ (μ.E (future ν))^2 + b

theorem Spread.weaken (h : Spread μ a) (he : a ≤ b) : Spread μ b :=
  fun ν => (h ν).trans (add_le_add le_rfl he)

theorem Spread.top : Spread (point (⊤ : AddSubgroup G)) 0 := by
  intro ν
  simp

theorem Spread.cut {X : Type} [Fintype X] (p : Dist X) (c : X → AddSubgroup G)
    (h : ∀ U i, cost U (c i) ≤ b) : Spread (p.image c) (b^2) := by
  intro ν
  rw [Dist.image_E,Dist.image_E]
  apply p.variance (f := fun i => future ν (c i))
  intro i j
  unfold future
  rw [← ν.sub]
  apply ν.abs_bound
  intro V
  rw [inf_comm (c i),inf_comm (c j)]
  have he := h V i
  have he' := h V j
  have hp := cost_nonneg (c i) V
  have hp' := cost_nonneg (c j) V
  unfold cost at *
  rw [abs_le]
  constructor <;> linarith

theorem Spread.join (h : Spread μ a) (h' : Spread ν b) :
    Spread (μ ⊠ₘ ν) (a+b) := by
  intro ξ
  rw [join_E,join_E]
  have he (U V : AddSubgroup G) :
      future ξ (U ⊓ V) = future (point U ⊠ₘ ξ) V := by
    simp [future,join_E,inf_assoc,inf_left_comm]
  have hf (U : AddSubgroup G) :
      (ν.E fun V => future ξ (U ⊓ V)) = future (ν ⊠ₘ ξ) U := by
    simp [future,join_E,inf_assoc]
  have hb (U : AddSubgroup G) :
      (ν.E fun V => future ξ (U ⊓ V) ^ 2) ≤ (future (ν ⊠ₘ ξ) U)^2 + b := by
    rw [← hf U]
    simp only [he]
    exact h' _
  apply le_trans (μ.mono hb)
  simp only [Dist.add,Dist.const,hf,← add_assoc]
  exact add_le_add (h _) le_rfl

theorem Spread.copies (h : Spread μ a) (m : ℕ) :
    Spread (ModuleSAT.copies μ m) (m*a) := by
  induction m with
  | zero => simpa using (Spread.top (G := G))
  | succ m ih => rw [copies_succ,Nat.cast_succ,add_mul,one_mul]; exact ih.join h

theorem Spread.l1 (h : Spread μ a) (ν : Law G) :
    μ.E (fun U => |future ν U - (μ ⊠ₘ ν).E hsize|) ≤ √a := by
  rw [join_E]
  exact l1_center μ (h ν)

theorem Spread.size (h : Spread μ a) :
    μ.E (fun U => hsize U ^ 2) ≤ (μ.E hsize)^2 + a := by
  have he : future (point (⊤ : AddSubgroup G)) = hsize := by funext U; simp [future]
  simpa only [he] using h (point ⊤)

theorem Spread.size_l1 (h : Spread μ a) :
    μ.E (fun U => |hsize U - μ.E hsize|) ≤ √a :=
  l1_center μ h.size

def dropBy (ν : Law G) (U : AddSubgroup G) := hsize U - future ν U

theorem dropBy_E (μ ν : Law G) :
    μ.E (dropBy ν) = μ.E hsize - (μ ⊠ₘ ν).E hsize := by
  unfold dropBy future
  rw [Dist.sub,join_E]

theorem Spread.loss_l1 (h : Spread μ a) (ν : Law G) :
    μ.E (fun U => |dropBy ν U - μ.E (dropBy ν)|) ≤ 2 * √a := by
  rw [dropBy_E]
  refine le_trans ?_ ((two_mul _).symm.le.trans' (add_le_add h.size_l1 (h.l1 ν)))
  rw [← μ.add]
  apply μ.mono
  intro U
  rw [dropBy,sub_sub_sub_comm]
  exact abs_sub _ _

end
end ModuleSAT

