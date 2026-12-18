import Incidence.Triples
import Incidence.ComponentLimit
open Real Selection Sockets OnePool MeasureTheory Finset Filter Topology
noncomputable section
namespace Codes.Density

open Stability
namespace Xor


def ends (p : Pr) : Ends := fun _ => becLaw p

theorem erase_feed (lift : Bool) (p : Pr) : feed lift (ends p) = fun _ => send 1 (becLaw p) := by
  funext i f
  exact (place lift i).const _

theorem erase_step (lift : Bool) (p : Pr) : step lift (ends p) = ends (p*p) := by
  funext i
  rw [step_exact,cavity,erase_feed,triple_cut]
  exact bec_product (send_chan _ _) (send_chan _ _) (bec_send p) (bec_send p)

theorem erase_site (lift : Bool) (p : Pr) : site lift (ends p) = log 2 * p.val ^ 3 := by
  rw [site,remaining,erase_feed,bec_stack (v:=fun _ => p) (by norm_num)
    (fun _ => send_chan _ _) (fun _ => bec_send _),bec_entropy,prod_const,card_univ,
    Fintype.card_fin]
  rfl

theorem erase_formula (lift : Bool) (p r : Pr) :
    bethe lift (ends p) (ends r) = (p.val ^ 3 + r.val ^ 3 - 3*p.val*r.val)/2 := by
  rw [bethe,erase_site,erase_site]
  unfold ends
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,bec_pair]
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  field_simp
  ring

def admissible (lift tie : Bool) (x : Ends) :=
  (∀ i, Bary fair (x i)) ∧ (tie = true → pooled lift x)

theorem fixed_optimum (lift : Bool) :
    IsGreatest {z | ∃ a b, closed lift a b ∧ bethe lift a b = z} 0 := by
  refine ⟨⟨ends 0,ends 0,?_,?_⟩,?_⟩
  · simp [closed,erase_step]
  · simp [erase_formula]
  rintro _ ⟨a,b,h,rfl⟩
  rw [consistent h]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (pair_pos _ _)) (by positivity)

theorem unrestricted (lift tie : Bool) :
    IsGreatest {z | ∃ a b, admissible lift tie a ∧ admissible lift tie b ∧
        bethe lift a b = z} (1/2) := by
  have ha (u : Pr) : admissible lift tie (ends u) :=
    ⟨fun _ => bec_mean u,fun _ _ _ => rfl⟩
  refine ⟨⟨ends 0,ends 1,ha _,ha _,?_⟩,?_⟩
  · simp [erase_formula]
  rintro _ ⟨a,b,_,_,rfl⟩
  exact ceiling _ _ _

open Codes.Pools in
def graphBits (lift : Bool) (n : ℕ) :=
  if lift then (Selection.Dist.uniform (Lift n × Lift n)).E
    (fun p => conditionalBits (lifted (p.2 * p.1⁻¹))) / (2*n)
  else (Selection.Dist.uniform (Wiring n × Wiring n)).E
    (fun p => conditionalBits (p.2 * p.1⁻¹)) / (2*n)

/-- The three clauses of Theorem 2. The graph limit is obtained by counting components,
independently of either of the optimization arguments. -/
theorem half_bit (lift : Bool) :
    Tendsto (graphBits lift) atTop (𝓝 0) ∧
    IsGreatest {z | ∃ a b, closed lift a b ∧ bethe lift a b = z} 0 ∧
    ∀ tie, IsGreatest {z | ∃ a b, admissible lift tie a ∧ admissible lift tie b ∧
      bethe lift a b = z} (1/2) :=
  ⟨by cases lift
      · exact Codes.Pools.two_pools
      · exact Codes.Pools.six_lift,
    fixed_optimum _,unrestricted _⟩
end Xor
end Codes.Density

