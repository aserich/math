module

public import Capacity.Decoder
public import Capacity.Simulate

/-! Joint probability space for the analysis. Routing keys are
independent of the hidden labels and physical observations. -/
@[expose] public section
namespace Capacity
noncomputable section

namespace Net
variable {ι : Type} [Fintype ι] [DecidableEq ι] (N : Net ι) (Q : Ch N.P.Visible)

abbrev Ticket := N.Key × (N.F.Z → N.P.Batch × Q.Y)
abbrev World := N.H.G → N.Ticket Q

def tableLaw := (FD.unif N.P.Batch).join fun w ↦ Q.law w.1
def ticket : FD (N.Ticket Q) :=
  (FD.unif N.Key).tensor (FD.pi fun _ : N.F.Z ↦ N.tableLaw Q)
abbrev space := FD.bank N.H.G (N.ticket Q)

def keys (x : N.World Q) : N.Keys := fun g ↦ (x g).1
def sheet (x : N.World Q) : N.Sheet := fun l ↦ ((x l.2).2 l.1).1
def data (x : N.World Q) : N.Loc → Q.Y := fun l ↦ ((x l.2).2 l.1).2
def localV (z : N.F.Z) (v : N.Ticket Q) : N.P.Visible × Q.Y :=
  ((v.2 z).1.1,(v.2 z).2)
def localP (z : N.F.Z) (j : N.P.Punct) (v : N.Ticket Q) : B₂ × Unit :=
  ((v.2 z).1.2 j,())

theorem key_read (i : ι) (a : N.P.Label i) (f : N.F.J → N.P.Label i → ℝ) :
    (N.ticket Q).E (fun v ↦ f v.1.1 (v.1.2 i - a)) =
    (FD.unif N.F.J).E (fun j ↦ (FD.unif (N.P.Label i)).E (f j)) := by
  rw [ticket,FD.tensor_E]
  simp only [FD.const]
  rw [← FD.unif_tensor,FD.tensor_E,← FD.unif_pi]
  apply FD.agree
  intro j
  refine (FD.pi_E_coord _ i (fun b ↦ f j (b-a))).trans ?_
  exact (FD.map_E _ (Equiv.subRight a) (f j)).symm.trans
    (congrArg (fun r ↦ r.E (f j)) (FD.unif_map_equiv (Equiv.subRight a)))

theorem local_read (z : N.F.Z) (f : N.P.Batch × Q.Y → ℝ) :
    (N.ticket Q).E (fun v ↦ f (v.2 z)) =
    (FD.unif N.P.Visible).E (fun a ↦ (FD.unif (N.P.Punct → B₂)).E fun b ↦
      (Q.law a).E fun y ↦ f ((a,b),y)) := by
  simp only [ticket,FD.tensor_E,FD.const,FD.pi_E_coord,tableLaw,FD.join_E]
  rw [← FD.unif_tensor,FD.tensor_E]

theorem localV_read (z : N.F.Z) (f : N.P.Visible × Q.Y → ℝ) :
    (N.ticket Q).E (fun v ↦ f (N.localV Q z v)) = (N.P.prior.join Q.law).E f := by
  refine (N.local_read Q z (fun w ↦ f (w.1.1,w.2))).trans ?_
  have he : N.P.prior = FD.unif N.P.Visible := FD.unif_pi (A:=fun _ : N.P.Coord ↦ B₂)
  simp only [FD.const,FD.join_E,he]

theorem localP_read (z : N.F.Z) (j : N.P.Punct) (f : B₂ × Unit → ℝ) :
    (N.ticket Q).E (fun v ↦ f (N.localP Q z j v)) = (fair.join (Ch.null B₂).law).E f := by
  refine (N.local_read Q z (fun w ↦ f (w.1.2 j,()))).trans ?_
  simp only [FD.const]
  rw [← FD.unif_pi (A:=fun _ : N.P.Punct ↦ B₂)]
  refine (FD.pi_E_coord (fun _ : N.P.Punct ↦ fair) j (fun b ↦ f (b,()))).trans ?_
  change _ = (fair.join (fun _ ↦ FD.pure ())).E f
  simp only [FD.join_E,FD.pure_E]

theorem bit_read (z : N.F.Z) (i : ι) (q : Bool) (a : N.P.Label i) (f : B₂ → ℝ) :
    (N.ticket Q).E (fun v ↦ f (N.P.bit (v.2 z).1 i q a)) = fair.E f := by
  cases q
  · refine (N.local_read Q z (fun w ↦ f (w.1.2 ⟨i,(N.P.split i a).1⟩))).trans ?_
    simp only [FD.const]
    rw [← FD.unif_pi (A:=fun _ : N.P.Punct ↦ B₂)]
    exact FD.pi_E_coord (fun _ : N.P.Punct ↦ fair) ⟨i,(N.P.split i a).1⟩ f
  refine (N.localV_read Q z (fun w ↦ f (w.1 ⟨i,a.1⟩))).trans ?_
  rw [FD.join_E]
  simp only [FD.const]
  exact FD.pi_E_coord (fun _ : N.P.Coord ↦ fair) ⟨i,a.1⟩ f

end Net
end
end Capacity

