module
public import Profiles.Degrade

@[expose] public section
namespace Profiles
open Real Finset Filter Topology
noncomputable section
open Sockets Selection
variable {X Y I J A B T U S Q : Type} {a b c d : ℝ} {k m n : ℕ}
variable [Fintype Q]
variable [DecidableEq T] [Fintype T]

namespace Population
variable (P : Population T Q b)
variable (n : ℕ) (u : T → Selection.Dist Q) (x : T → Trial Q) (l : T)

variable [Nonempty Q]

omit [Fintype T] in
theorem thin :
    Thinned (P.update x l) (P.left.pick l) (P.left.share n l)
      (fun i => P.openPort x i.1 i.2) (P.left.sliceList n) (P.left.loss n l) :=
  ⟨fun _ hf => (P.left.law l (P.pos l)).formula _ hf,
    (P.left.law l (P.pos l)).nn,fun i _ => P.left.share_le n _ (P.pos l) i,
    P.left.loss_eq _ _,P.left.loss_pos _ _⟩

omit [Fintype T] in
theorem residual_exists :
    ∃ p : Selection.Dist Q, ∀ j, P.left.loss n l * p j = P.prior l j -
      ∑ i ∈ P.left.sliceList n, P.left.share n l i * i.1.prior j := by
  let y := fun _ : T => pureLaw (Selection.Dist.uniform Q)
  obtain ⟨p,hp,_⟩ := (P.thin n y l).fill (P.bary y l)
  refine ⟨p,fun j => ?_⟩
  have he := hp j
  simp_rw [fun a i => P.open_bary y a i j] at he
  exact he

def residual (l : T) := (P.residual_exists n l).choose

theorem included : ∀ l,
    Below ((P.grid n (P.residual n)).update x l) (P.update x l) := by
  let u := P.residual n
  let R := P.grid n u
  intro l
  obtain ⟨p,hp,h⟩ := (P.thin n x l).fill (P.bary x l)
  have he : p = u l := by
    apply Selection.Dist.ext
    intro j
    have hh := hp j
    simp_rw [fun a i => P.open_bary x a i j] at hh
    exact mul_left_cancel₀ (P.left.loss_pos _ _).ne'
      (hh.trans ((P.residual_exists n l).choose_spec j).symm)
  subst p
  refine h (fun i => R.openPort x i.1 i.2)
    (fun i _ => P.weaker n u x _ _) (R.update x l) ?_
  intro f hf
  rw [R.update_formula x l hf]
  exact P.left.padded_average n l (g := fun a => P.blankOwner a (u a))
    (fun _ => rfl) (fun i => av (R.openPort x i.1 i.2) f)
    (fun j => f (u j)) fun j i => by
      change av ((P.grid n u).openPort x (P.blankOwner j (u j)) i) f = _
      rw [P.skip_hole,av_pure]

def rounded := P.grid n (P.residual n)

theorem rounded_conv : Tendsto (fun n => P.rounded n) atTop (𝓝 P) :=
  P.grid_conv (fun n => P.residual n)

end Population

end
end Profiles

