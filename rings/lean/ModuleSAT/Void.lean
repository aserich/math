module
public import ModuleSAT.Dependence

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F : Type} [AddCommGroup G] [AddCommGroup F] [Fintype G] [Fintype F]
  {k : ℕ} {p : Dist (G →+ F)} {q : Dist F} {w : Marks G F k} {n m h l j v : ℕ}
  {A B C : Instance G F k n m} {S T R : Finset (Fin m)} {r : Fin m}
  {J L : Finset (Finset (Fin m))} {V : Finset (Fin n)} {a b t u ε δ : ℝ}

theorem exp_linear (hu : 0 ≤ u) : |1-u - exp (-u)| ≤ u*u := by
  have hh : exp (-u) ≤ 1 - u + u*u := by
    rw [exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
    calc
      (1:ℝ) ≤ 1 + u*u*u := le_add_of_nonneg_right (by positivity)
      _ = (1-u+u*u)*(u+1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_one_le_exp _)
        (by nlinarith [sq_nonneg (u-1)])
  exact abs_le.mpr ⟨by linarith, by nlinarith [add_one_le_exp (-u)]⟩

theorem void_sum {x y z : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1) (ha : 0 ≤ a)
    (hx : |x - exp (-(a*u))| ≤ a*u*(b+u))
    (hy : |y-u*x| ≤ u*b) (hz : z = x-y) :
    |z - exp (-((a+1)*u))| ≤ (a+1)*u*(b+u) := by
  have he' : (1-u) * |x - exp (-(a*u))| ≤ a*u*(b+u) :=
    (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans hx
  have hm : |(1-u - exp (-u)) * exp (-(a*u))| ≤ u*u := by
    rw [abs_mul,abs_of_pos (exp_pos _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (exp_le_one_iff.mpr (by
      exact neg_nonpos.mpr (mul_nonneg ha hu)))).trans (exp_linear hu)
  rw [← abs_of_nonneg (sub_nonneg.mpr hv),← abs_mul] at he'
  rw [hz,show -((a+1)*u) = -u + -(a*u) by ring,exp_add]
  exact abs_le.mpr ⟨by linarith [(abs_le.mp he').1,(abs_le.mp hm).1,(abs_le.mp hy).2],
    by linarith [(abs_le.mp he').2,(abs_le.mp hm).2,(abs_le.mp hy).1]⟩

variable [NeZero n]

theorem void_estimate (w : Marks G F k) (q : Dist F) (hj : J ⊆ family m l) :
    |voidProb w q n J - exp (-(J.card * hitRate w q n l))| ≤
      J.card * hitRate w q n l * (errorRate k l m n (hitRate w q n l) + hitRate w q n l) := by
  induction J using Finset.induction_on with
  | empty => simp [voidProb,chance,absent,mask]
  | @insert S J hs ih =>
    obtain ⟨hc,hh⟩ := insert_subset_iff.mp hj
    rw [card_insert_of_notMem hs,Nat.cast_succ]
    exact void_sum (hit_nonneg _ _ _) (hit_le _ _ _) (Nat.cast_nonneg _) (ih hh)
      (dependence _ _ hh (family_mem.mp hc) hs) (void_step _ _ _ _)

end
end ModuleSAT

