module

public import Capacity.Cut
public import Capacity.Systematic
public import Capacity.Site

/-! Repack the visible bit vector as one independent binary label
per sender, with the same side information on every cut. -/
@[expose] public section
namespace Capacity
noncomputable section

namespace Ch
variable {A B : Type} [Fintype A] [Fintype B]
theorem gain_map (p : FD A) (f : A → B) (x y : Ch B) :
    (pull f y).gain p (pull f x) = y.gain (p.map f) x := by
  exact congrArg₂ (· - ·) (p.pay_map f (x.pair y).law) (p.pay_map f x.law)
end Ch

namespace Layout
variable {ι : Type} (P : Layout ι)
abbrev Words (i : ι) := Bits (P.n i)
def pack : P.Visible ≃ MAC.Input P.Words :=
  ⟨fun x i j ↦ x ⟨i,j⟩,fun v j ↦ v j.1 j.2,fun _ ↦ rfl,fun _ ↦ rfl⟩

variable [Fintype ι] [DecidableEq ι]

theorem pack_law : P.prior.map P.pack = FD.pi (fun i ↦ FD.unif (P.Words i)) := by
  have he : P.prior = FD.unif P.Visible := FD.unif_pi (A:=fun _ : P.Coord ↦ B₂)
  rw [he,FD.unif_map_equiv,FD.unif_pi]

theorem pack_cut (W : Ch (MAC.Input P.Words)) (S : Finset ι) :
    P.I (Ch.pull P.pack W) S = MAC.cut W (fun i ↦ FD.unif (P.Words i)) S := by
  let f := fun u ↦ MAC.other S (P.pack u)
  have hlo : Ch.see (P.other S) ≤ Ch.see f :=
    Ch.see_of (fun v j ↦ v ⟨j.val.1,j.property⟩ j.val.2) (fun _ ↦ rfl)
  have hhi : Ch.see f ≤ Ch.see (P.other S) :=
    Ch.see_of (fun v i j ↦ v ⟨⟨i.val,j⟩,i.property⟩) (fun _ ↦ rfl)
  rw [MAC.cut,← pack_law,← Ch.gain_map]
  exact le_antisymm (Ch.gain_anti P.prior hhi _) (Ch.gain_anti P.prior hlo _)

variable {X : ι → Type} [∀ i,Fintype (X i)]
def shaped (W : Ch (MAC.Input X)) (f : ∀ i,P.Words i → X i) :=
  Ch.pull P.pack (Ch.pull (MAC.applyEach f) W)

theorem shaped_cut (W : Ch (MAC.Input X)) (f : ∀ i,P.Words i → X i) (S : Finset ι) :
    P.I (P.shaped W f) S = MAC.cut W (fun i ↦ (FD.unif (P.Words i)).map (f i)) S := by
  rw [shaped,pack_cut,MAC.cut_map]

end Layout
end
end Capacity

