module
public import Extremes.Channel

@[expose] public section
namespace Selection.Extremes
open Real MeasureTheory Finset Filter Topology
noncomputable section

variable {k : ℕ} {a b θ t : ℝ} {μ ν : Trial Bool}


variable {S : Finset (Fin k)} {B : Finset (Finset (Fin k))}

structure System (B : Finset (Finset (Fin k))) : Prop where
  disjoint : Apart B
  wide : ∀ S ∈ B, 2 ≤ S.card

theorem System.has (d : System B) (S) (hs : S ∈ B) : S.Nonempty :=
  card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (d.wide S hs))

theorem info_all (d : System B) (θ : ℝ) :
    truth prior (interactionRate θ B) = bitInfo θ * B.card := by
  let w : Fin k → Bool → ℝ := fun _ => spin
  have h : ∀ _i : Fin k, Mean prior.E := fun _ => prior.E_mean
  have c : ∀ i, Continuous (w i) := fun _ => continuous_of_discreteTopology
  have m : prior.E spin = 0 := (mag_mean _).trans mag_prior
  have s (i : Fin k) : Supports prior.E {x | Ternary (w i x)} :=
    fun {_} cf hf => prior.E_mean.pos cf (fun x _ => hf x (Or.inr (spin_abs _)))
  have he := table_phi (D:=fun _ => prior.E) h c (fun _ => m) s d.disjoint d.has θ
  rw [tensor_same,batch_finite] at he
  simp only [w,spin_abs,prior.E_mean.const,prod_const_one,sum_const,nsmul_eq_mul,mul_one] at he
  exact he

theorem mixed_info {ρ : Fin k → Trial Bool} {v : Fin k → ℝ}
    (d : System B) (θ : ℝ) (e : ∀ i, BEC (ρ i) (v i)) :
    tensor (fun i => av (ρ i)) (interaction (interactionRate θ B)) =
     bitInfo θ * ∑ S ∈ B, ∏ i ∈ S, v i := by
  have he := table_phi (D := fun i => av (ρ i)) (w := fun _ => mag) (fun _ => av_mean _)
    (fun _ => mag_ct) (fun i => mag_bary (e i).mean) (fun i => (e i).support) d.disjoint d.has θ
  simp only [fun i => (e i).strength] at he
  unfold interaction
  simp only [table_multi d.disjoint]
  exact he

theorem bec_energy (d : System B) (θ : ℝ) (e : BEC μ a) :
    energy (interactionRate θ B) μ = bitInfo θ * ∑ S ∈ B, a ^ S.card := by
  have he := mixed_info d θ (ρ := fun _ => μ) (v := fun _ => a) (fun _ => e)
  rw [tensor_same] at he
  simp only [prod_const] at he
  exact he

theorem replacement (W : (Fin k → Bool) → ℝ) (μ : Trial Bool) (j : Fin k) :
    prior.E (fun c => batch (av μ) k fun u => phi (slice W u j c)) =
      tensor (fun i => av (Function.update (fun _ => μ) j reveal i)) (interaction W) := by
  have hu : (fun i => av (Function.update (fun _ => μ) j reveal i)) =
      Function.update (fun _ => av μ) j (av reveal) := by
    funext i
    by_cases h : i = j <;> simp [h]
  rw [hu,tensor_update (fun _ => av_mean _) (av_mean _) (interaction_ct _),tensor_same,
    ← ((av_mean μ).iid k).average prior (w := fun c q => phi (slice W q j c))
      (fun c => phi_ct.comp ((continuous_apply c).comp (slice_u W j)))]
  apply congrArg (batch _ _)
  funext u
  have ce : Continuous (fun x => interaction W (Function.update u j x)) :=
    (interaction_ct W).comp ((continuous_const (y := u)).update j continuous_id)
  rw [reveal,mixture_eq _ _ _ ce]
  rfl

end
end Selection.Extremes
