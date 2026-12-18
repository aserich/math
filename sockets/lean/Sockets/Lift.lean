module
public import Sockets.Kernels

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {k n : ℕ}

abbrev EdgePerms (n k : ℕ) := Fin k → Equiv.Perm (Fin n)
abbrev LiftDesign (n k : ℕ) := Design n (id : Fin k → Fin k)

/-- Match a factor copy to a variable copy independently for each base edge. -/
def wireLift (σ : EdgePerms n k) : LiftDesign n k :=
  ⟨⟨fun z => (σ z.2 z.1,z.2),fun z => ((σ z.2).symm z.1,z.2),
    fun z => by simp,fun z => by simp⟩,fun _ => rfl⟩

theorem same_port (e : LiftDesign n k) (x : Fin n) (i : Fin k) :
    ((e.val (x,i)).1,i) = e.val (x,i) :=
  Prod.ext rfl (wire_tag e (x,i)).symm

def edgesOf (e : LiftDesign n k) (i : Fin k) : Equiv.Perm (Fin n) :=
  ⟨fun x => (e.val (x,i)).1,fun x => ((e⁻¹).val (x,i)).1,
    fun x => by dsimp only; rw [same_port,deck_inv],
    fun x => by dsimp only; rw [same_port,deck_inv']⟩

def liftEquiv (n k : ℕ) : EdgePerms n k ≃ LiftDesign n k where
  toFun := wireLift
  invFun := edgesOf
  left_inv σ := by funext i; exact Equiv.ext (fun _ => rfl)
  right_inv e := deck_ext fun z => same_port e z.1 z.2

theorem lift_count (n k : ℕ) :
    Fintype.card (LiftDesign n k) = (n.factorial)^k := by
  rw [← Fintype.card_congr (liftEquiv n k)]
  simp [EdgePerms,Fintype.card_perm]

theorem iid_lift (f : LiftDesign n k → ℝ) :
    (iid (Dist.uniform (Equiv.Perm (Fin n))) k).E (fun σ => f (wireLift σ)) =
      (wireLaw n id).E f := by
  rw [iid,← batch_finite,batch_uniform]
  exact Dist.uniform_comp (liftEquiv n k) f

/-- Pooling two ports already gives more wirings at one copy. -/
theorem pooled_pair :
    1 = Fintype.card (LiftDesign 1 2) ∧
    2 ≤ Fintype.card (Design 1 (fun _ : Fin 2 => ())) := by
  refine ⟨by simp [lift_count],?_⟩
  let X := Design 1 (fun _ : Fin 2 => ())
  let e : X := ⟨Equiv.swap (0,0) (0,1),fun _ => rfl⟩
  have hn : e ≠ 1 := by
    intro he
    have hh := congrArg (fun z : X => z.val (0,0)) he
    change Equiv.swap (0,0) (0,1) (0,0) = ((0,0) : Wire 1 2) at hh
    simp at hh
  exact Fintype.one_lt_card_iff_nontrivial.mpr ⟨e,1,hn⟩

end
end Sockets

