module
public import UE.Palette

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {k n m l j T : ℕ}
  {a b c t r p s ε δ γ : ℝ} {S : Finset V} {x y : Table V m k}

namespace Market
variable (d : Market k)

omit [Fintype V] in
theorem votes_wire (x : Table V m k) (v) (t : ℕ) :
    d.votes x v t =
      ∑ i : Link m k, mask (flat x i = v) * mask (d.chosen x t i.1 = i.2) := by
  rw [votes_sum,Fintype.sum_prod_type]
  simp [mask_def,mul_ite,flat]

omit [Fintype V] in
theorem load_eq (x : Table V m k) (v) :
    load (flat x) (d.record x) d.weight v = d.meanLoad x v := by
  let f (i : Link m k) := d.weight (d.record x i)
  have he : load (flat x) (d.record x) d.weight v =
      ∑ i, mask (flat x i = v)*f i := by
    change (∑ i : {i // flat x i = v}, f i.val) = _
    rw [← sum_subtype (univ.filter (fun i => flat x i = v))
      (p := fun i => flat x i = v) (by simp) f,sum_filter]
    simp [mask_def,ite_mul]
  rw [he,meanLoad,← Fin.sum_univ_eq_sum_range]
  simp only [f,weight_record,← mul_div_assoc,← Finset.sum_div,votes_wire,Finset.mul_sum]
  exact congrArg (· / (d.T:ℝ)) sum_comm

theorem excess_eq (x : Table V m k) :
    excess (flat x) (d.record x) d.weight d.b = d.bill x := by
  simp only [excess,bill,load_eq]

end Market

abbrev Switch (m k : ℕ) := Equiv.Perm (Link m k)

def shuffle (x : Table V m k) (g : Switch m k) : Table V m k :=
  fun i j => flat x (g (i,j))

omit [Fintype V] [DecidableEq V] in
theorem shuffle_undo (x : Table V m k) (g : Switch m k) : shuffle (shuffle x g) g.symm = x := by
  funext i j
  change flat x (g (g.symm (i,j))) = _
  rw [g.apply_symm_apply]
  rfl

def Respects {C : Type} (r : Link m k → C) (g : Switch m k) :=
  ∀ i, r (g i) = r i

theorem Respects.undo {C : Type} {r : Link m k → C} {g : Switch m k}
    (h : Respects r g) : Respects r g.symm := by
  intro i
  exact (h (g.symm i)).symm.trans (by rw [g.apply_symm_apply])

end
end UE

