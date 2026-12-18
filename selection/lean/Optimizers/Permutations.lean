module
public import Optimizers.Scaling

@[expose] public section
namespace Selection.Optimizers
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Dist Q}
  {W : (Fin k → Q) → ℝ} {L K : Rate Q} {μ ν : Trial Q} {v : Q → ℝ}
variable {N m : ℕ} {h δ s ε T z r opt : ℝ} {Ψ : Statistic Q}
variable {J : Type} [Fintype J] {V : J → Q → ℝ}

variable [Nonempty Q]

def Rays (M : AddSubmonoid (Q → ℝ)) (v : Q → ℝ) : Prop :=
  ∀ (e : Equiv.Perm Q) (c : ℝ), 0 ≤ c → (fun i => c * v (e i)) ∈ M

def Constants (M : AddSubmonoid (Q → ℝ)) : Prop := ∀ c : ℝ, (fun _ : Q => c) ∈ M

theorem signed {M : AddSubmonoid (Q → ℝ)} (hc : Constants M) (h : Rays M v)
    (e : Equiv.Perm Q) (c : ℝ) : (fun i => c * v (e i)) ∈ M := by
  classical
  by_cases hn : 0 ≤ c
  · exact h e c hn
  obtain ⟨i⟩ := ‹Nonempty Q›
  let f (g : Equiv.Perm Q) (j : Q) := -c * v (g j)
  have he (j : Q) : ∑ g, f g i = ∑ g, f g j := by
    simpa [f, Equiv.mulRight,Equiv.Perm.mul_apply] using
      Equiv.sum_comp (Equiv.mulRight (Equiv.swap j i)) (fun g : Equiv.Perm Q => f g j)
  have hm := M.sum_mem (t:=univ.erase e) (f:=f) (fun g _ => h g (-c) (by linarith))
  refine (show (fun i => c * v (e i)) = (∑ g ∈ univ.erase e, f g) +
    (fun _ => -(∑ g, f g i)) from ?_) ▸ M.add_mem hm (hc _)
  funext j
  rw [Pi.add_apply,he j,Finset.sum_apply,← add_sum_erase _ _ (mem_univ e)]
  dsimp [f]
  ring

omit [Nonempty Q] in
theorem swap_sum [DecidableEq Q] (w : Q → ℝ) (hz : ∑ i, w i = 0)
    (i z : Q) (c : ℝ) :
    (∑ j, c*w (Equiv.swap i j z)) + (-c * ((Fintype.card Q:ℝ)-1)) * w z + -(c*w i)
      = if z = i then -c * (Fintype.card Q:ℝ) * w i else 0 := by
  by_cases h : z = i
  · subst z
    simp [← mul_sum,hz]
    ring
  have hw (j) : c*w (Equiv.swap i j z) = c*w z + if z=j then c*w i - c*w z else 0 := by
    by_cases hj : z=j
    · subst j
      simp
    · simp [Equiv.swap_apply_of_ne_of_ne h hj,hj]
  simp only [hw,sum_add_distrib,Finset.sum_ite_eq,mem_univ,ite_true,sum_const,card_univ,nsmul_eq_mul,h,ite_false]
  ring

end
end Selection.Optimizers
