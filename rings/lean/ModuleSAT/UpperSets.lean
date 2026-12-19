module
public import ModuleSAT.Ordered

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Finite G] [Finite F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}

def above (S : AddSubgroup G) : Rate G := fun U => mask (S ≤ U)
def hit (S : AddSubgroup G) : Rate G := fun U => mask (¬S ≤ U)

omit [Finite G] in
theorem above_meet (S T C : AddSubgroup G) :
    above S (T ⊓ C) = above S T * (1 - hit S C) := by
  simp [above,hit,le_inf_iff,mask_and,mask_not]

theorem upper_single (T : AddSubgroup G) : ∃ c : Rate G, ∀ U : AddSubgroup G,
    mask (U=T) = charge c (fun S => above S U) := by
  classical
  induction T using WellFoundedGT.induction with
  | ind T ih =>
    let J := univ.filter fun W => T < W
    choose! d hd using ih
    refine ⟨fun S => mask (S=T) - ∑ W ∈ J, d W S,fun U => ?_⟩
    have hh : (∑ W ∈ J, charge (d W) (fun S => above S U)) = mask (T < U) := by
      rw [sum_congr rfl (g := fun W => mask (U=W)) (fun W h => (hd W (mem_filter.mp h).2 U).symm)]
      simp [mask]
    unfold charge at *
    simp only [sub_mul,sum_sub_distrib,Finset.sum_mul]
    rw [Finset.sum_comm (s := univ) (t := J),hh]
    have he : (∑ S, mask (S = T) * above S U) = above T U := by simp [mask,ite_mul]
    rw [he]
    by_cases h : T ≤ U
    · rcases h.eq_or_lt with rfl|hl
      · simp [above,mask]
      simp [above,mask,hl,hl.le,hl.ne']
    have hne : U ≠ T := by rintro rfl; exact h le_rfl
    simp [above,mask,h,hne,mt le_of_lt h]

/-- Every observable of an intersection is a finite sum of survival tests. -/
theorem upper_exists (f : Rate G) :
    ∃ c : Rate G, ∀ U, f U = charge c (fun S => above S U) := by
  classical
  choose d hd using upper_single (G := G)
  refine ⟨fun S => ∑ T, f T * d T S,fun U => ?_⟩
  unfold charge
  simp only [Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  change f U = ∑ T, f T * charge (d T) (fun S => above S U)
  simp_rw [← hd]
  simp [mask,mul_ite]

def coeff (f : Rate G) := (upper_exists f).choose

theorem upper_sum (f : Rate G) (U : AddSubgroup G) :
    f U = charge (coeff f) (fun S => above S U) :=
  (upper_exists f).choose_spec U

theorem upper_law (μ : Law G) (f : Rate G) :
    μ.E f = charge (coeff f) (fun S => μ.E (above S)) := by
  rw [charge_E μ _ (fun U S => above S U)]
  exact μ.eq (upper_sum f)

theorem upper_ext (h : ∀ S, μ.E (above S) = ν.E (above S)) : μ = ν := by
  apply Dist.ext_E
  intro f
  rw [upper_law,upper_law ν]
  simp only [h]

theorem upper_change (f : Rate G) (U C : AddSubgroup G) :
    f U - f (U ⊓ C) = charge (coeff f) (fun S => above S U * hit S C) := by
  rw [upper_sum f U,upper_sum f (U ⊓ C),← charge_sub]
  congr 1
  funext S
  simp only [Pi.sub_apply,above_meet]
  ring

def effect (μ : Law G) (f : Rate G) : Rate G := fun C => μ.E fun U => f U - f (U ⊓ C)

theorem effect_expansion (μ : Law G) (x f : Rate G) :
    charge x (effect μ f) = charge (coeff f) (fun S => μ.E (above S) * charge x (hit S)) := by
  unfold effect
  simp_rw [upper_change]
  simp only [charge,Dist.sum,Dist.left,Dist.right,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro S _
  apply sum_congr rfl
  intro C _
  ring

end
end ModuleSAT

