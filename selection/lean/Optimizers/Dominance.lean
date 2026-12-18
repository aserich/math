module
public import Optimizers.Limit

@[expose] public section
namespace Selection.Optimizers
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Dist Q}
  {W : (Fin k → Q) → ℝ} {L K : Rate Q} {μ ν : Trial Q} {v : Q → ℝ}
variable {N m : ℕ} {h δ s ε T z r opt : ℝ} {Ψ : Statistic Q}
variable {J : Type} [Fintype J] {V : J → Q → ℝ}

def Dominates (a b : ℝ) (μ ν : Trial Q) : Prop :=
  ∀ v ∈ box Q a b, probe μ v ≤ probe ν v

theorem finite_dominance (H : Window W a b) (hk : 1 ≤ k) (ht : 0 ≤ T)
    (ho : Optimum p W T 0 opt) {ι : Type} {S : Finset ι}
    {w : ι → Q → ℝ} (hw : ∀ i ∈ S, w i ∈ box Q a b) :
    ∃ μ, Best p W T opt μ ∧ ∀ i ∈ S, ∀ ν, Best p W T opt ν → probe ν (w i) ≤ probe μ (w i) := by
  classical
  obtain ⟨μ,hμ,h⟩ := thin_limit (ok_sum H.pos.le H.one hw) H.bound ht ho
  refine ⟨μ,hμ,fun i hi ν hν => ?_⟩
  let x := Function.update (fun _ : ι => μ) i ν
  have hx (j) (_ : j ∈ S) : Best p W T opt (x j) := by
    by_cases hj : j = i
    · simpa only [hj,x,Function.update_self] using hν
    · simpa only [x,Function.update_of_ne hj] using hμ
  have hsum : ∑ j ∈ S, probe (x j) (w j) ≤ ∑ j ∈ S, probe μ (w j) := by
    have hc := one_combination S w 1 μ
    rw [one_smul,one_mul] at hc
    rw [← hc]
    exact h _ fun _ hs _ hu => finite_comparison H hk ht ho hs hw hx hu
  rw [← add_sum_erase _ _ hi,← add_sum_erase S (fun j => probe μ (w j)) hi] at hsum
  rw [show ∑ j ∈ S.erase i, probe (x j) (w j) = ∑ j ∈ S.erase i, probe μ (w j) by
        exact sum_congr rfl fun j hj => by simp only [x,Function.update_of_ne (mem_erase.mp hj).1],
      show x i = ν by simp [x]] at hsum
  exact le_of_add_le_add_right hsum

theorem best_compact (hw : ∀ i, W i ∈ Set.Icc (0:ℝ) b)
    (hb : 1 ≤ b) (ht : 0 ≤ T) (p : Dist Q) (opt : ℝ) :
    IsCompact {μ | Best p W T opt μ} := by
  have l : Valid (0:Rate Q) b := Valid.zero hb
  have v : Varies fun _ : Trial Q => (0:Rate Q) := l.fixed
  have hc : Continuous (response p W T 0) := response_ct p continuous_const continuous_const
    continuous_id @v (fun _ => l) (fun _ => hw) (fun _ => ht)
  have hd : Continuous (value p W T 0) := value_ct p continuous_const continuous_const
    continuous_id @v (fun _ => l) (fun _ => hw) (fun _ => ht)
  exact ((isClosed_eq hc continuous_id).inter (isClosed_eq hd continuous_const)).isCompact

theorem common (H : Window W a b) (hk : 1 ≤ k) (ht : 0 ≤ T)
    (ho : Optimum p W T 0 opt) :
    ∃ μ, Best p W T opt μ ∧ ∀ ν, Best p W T opt ν → Dominates a b ν μ := by
  let D := fun v : ↥(box Q a b) => {μ : Trial Q | ∀ ν, Best p W T opt ν → probe ν v.val ≤ probe μ v.val}
  have hc (v) : IsClosed (D v) := by
    simp only [D,Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const (av_ct (ridge_p _))
  have hk' := best_compact H.bound H.one ht p opt
  suffices h : ({μ | Best p W T opt μ} ∩ ⋂ v, D v).Nonempty by
    obtain ⟨μ,hμ,h⟩ := h
    exact ⟨μ,hμ,fun ν hn v hv => (Set.mem_iInter.mp h ⟨v,hv⟩) ν hn⟩
  apply hk'.inter_iInter_nonempty D hc
  intro S
  obtain ⟨μ,hμ,h⟩ := finite_dominance H hk ht ho (S:=S) (w:=Subtype.val) (fun v _ => v.property)
  exact ⟨μ,hμ,Set.mem_iInter₂.mpr h⟩

end
end Selection.Optimizers
