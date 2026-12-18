module
public import UE.Regret

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {k n m l j T : ℕ}
  {a b c t r p s ε δ γ : ℝ} {S : Finset V} {x y : Table V m k}

theorem iid_total {X : Type} [Fintype X] (P : UE.Dist X)
    (f : X → ℝ) (m) :
    (iid P m).E (fun x => ∑ i, f (x i)) = m*P.E f := by
  rw [Dist.sum (iid P m) univ (fun x i => f (x i))]
  simp [iid_at]

theorem iid_total_sq {X : Type} [Fintype X] (P : UE.Dist X)
    {f : X → ℝ} (hf : ∀ i, f i ∈ Set.Icc (0:ℝ) b) (m : ℕ) (u : ℝ) :
    (iid P m).E (fun x => ((∑ i, f (x i)) + u)^2) ≤
      (m*P.E f+u)^2 + b*(m*P.E f) := by
  induction m generalizing u with
  | zero => simp
  | succ m ih =>
    rw [iid_succ]
    have he (v : X) (x : Config X m) :
        (∑ i, f ((Fin.cons v x : Config X (m+1)) i)) + u =
        (∑ i, f (x i)) + (u+f v) := by
      rw [Fin.sum_univ_succ,Fin.cons_zero]
      simp only [Fin.cons_succ];ring
    simp_rw [he]
    refine (P.mono (fun v => ih (u+f v))).trans ?_
    have hq : P.E (fun v => f v ^ 2) ≤ b*P.E f := by
      rw [← P.left]
      exact P.mono fun v => by rw [sq];exact mul_le_mul_of_nonneg_right (hf v).2 (hf v).1
    have hu (v) : m*P.E f + (u+f v) = f v - (-(m*P.E f + u)) := by ring
    simp only [hu,Dist.add,Dist.const,Dist.square,Nat.cast_succ]
    linarith only [hq,sq_nonneg (P.E f)]

def Light (R : UE.Dist (Row V k)) (c : ℝ) :=
  ∀ v, R.E (fun u => (hist u v : ℝ)) * Fintype.card V ≤ c

theorem regular_light [Nonempty V] (k : ℕ) : Light (iid (uniformLaw V) k) k := by
  intro v
  rw [hist_mean]
  change k*(Fintype.card V:ℝ)⁻¹ * Fintype.card V ≤ k
  rw [mul_assoc,inv_mul_cancel₀ (by positivity),mul_one]

def sizeBudget (k : ℕ) (a c : ℝ) := (a*c+1)^2 + k*(a*c)

theorem Light.budget {R : UE.Dist (Row V k)} (h : Light R c)
    (ha : 0 ≤ a) (hm : (m:ℝ) ≤ a*Fintype.card V) :
    (iid R m).E (fun x => ∑ v, (degree x v+1)^2) ≤ Fintype.card V * sizeBudget k a c := by
  rw [Dist.sum _ univ (fun x v => (degree x v+1)^2)]
  have he (v : V) : (iid R m).E (fun x => (degree x v+1)^2) ≤ sizeBudget k a c := by
    let f (u : Row V k) := (hist u v:ℝ)
    have hf (u) : f u ∈ Set.Icc (0:ℝ) k :=
      ⟨Nat.cast_nonneg _,Nat.cast_le.mpr ((hist_le u v).trans_eq (Fintype.card_fin _))⟩
    have hv : 0 ≤ R.E f := R.nonneg (fun _ => Nat.cast_nonneg _)
    have hs : m * R.E f ≤ a*c := (mul_le_mul_of_nonneg_right hm hv).trans
      (by rw [mul_assoc,mul_comm (Fintype.card V:ℝ)];exact mul_le_mul_of_nonneg_left (h v) ha)
    simp_rw [degree_sum]
    exact (iid_total_sq R hf m 1).trans (by unfold sizeBudget;gcongr)
  simpa [nsmul_eq_mul] using sum_le_sum (s := univ) (fun v _ => he v)

end
end UE

