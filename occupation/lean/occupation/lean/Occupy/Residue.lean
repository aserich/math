module
public import Occupy.Word

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
variable {r s k a b n m d j i : ℕ} {u x y z c t : ℝ}

def res (r s m : ℕ) (u : ℝ) (z : ZMod d) :=
  ∑ f : Word r m with (count f:ZMod d) = z, chance s u f

theorem res_nn (r s m : ℕ) (u : ℝ) (z : ZMod d) : 0 ≤ res r s m u z :=
  sum_nonneg fun _ _ => chance_nn _ _ _

theorem res_cont (r s m : ℕ) (z : ZMod d) : Continuous (fun t => res r s m t z) :=
  continuous_finsetSum _ fun _ _ => chance_cont _ _

theorem res_sum (r s m d : ℕ) [NeZero d] (u : ℝ) :
    ∑ z : ZMod d, res r s m u z = 1 := by
  simp only [res,sum_filter]
  rw [sum_comm]
  simp [chance_sum]

variable [NeZero d]

theorem res_convolution (r s m n : ℕ) (u : ℝ) (z : ZMod d) :
    res r s (m+n) u z = ∑ x : ZMod d, res r s m u x * res r s n u (z-x) := by
  simp only [res,sum_filter]
  rw [← (Fin.appendEquiv m n (α:=Fin (r+1))).sum_comp,Fintype.sum_prod_type]
  have hh (x : Word r m) (y : Word r n) :
      Fin.appendEquiv m n (x,y) = Fin.append x y := rfl
  simp only [hh,count_append,chance_append,Nat.cast_add,sum_mul,
    ite_mul,zero_mul]
  rw [sum_comm (s:=univ (α:=ZMod d))]
  simp only [sum_ite_eq,mem_univ,ite_true,mul_sum,mul_ite,mul_zero,
    eq_sub_iff_add_eq']

theorem word_exists (hr : 0 < r) (hs : 0 < s) (h : j ≤ m) :
    ∃ f : Word r m, count f = j ∧ 0 < raw s f := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  let a : Fin (r+1) := ⟨1,by omega⟩
  let f : Word r j := fun _ => a
  let g : Word r k := fun _ => 0
  refine ⟨Fin.append f g,?_,?_⟩
  · rw [count_append]
    simp [f,g,a,count]
  · unfold raw
    rw [Fin.prod_univ_add (a:=j) (b:=k)]
    simp [f,g,a,hr,hs]

theorem res_pos (hr : 0 < r) (hs : 0 < s) (u : ℝ) (z : ZMod d) :
    0 < res r s d u z := by
  obtain ⟨f,hf,h⟩ := word_exists hr hs z.val_lt.le
  refine sum_pos' (fun _ _ => chance_nn _ _ _)
    ⟨f,mem_filter.mpr ⟨mem_univ _,by rw [hf,ZMod.natCast_zmod_val]⟩,?_⟩
  have := mg_pos r s u
  unfold chance
  positivity
end
end Occupy
