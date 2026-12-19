module
public import ModuleSAT.LinearCase
public import ModuleSAT.KernelStatement

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Fintype G] [Fintype F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}
  {M N D R : ℕ → ℕ} {u' v' : ℕ → ℝ}
  {f g : Law G → ℝ}
  {H J : AddSubgroup F}
  {p : Dist (G →+ F)} {K : AddSubgroup G} {α β : G →+ F}
  {Y : G → AddSubgroup F}
  {q : Dist F} {Z : Batch G F k n m}

def satProb (p : Dist (G →+ F)) (q : Dist F) (k n : ℕ) [NeZero n] (m : ℕ) :=
  (experiment (iid p k) n m).E (rhsSuccess q)

theorem shifted_solution {z : G} (h : ∀ i, 0 < iid p k (Z i).1)
    (hc : box (Fin m) (targets p q k z) ≤ (mat Z).range) : rhsSuccess q Z = 1 := by
  apply Dist.supported
  intro b hb
  have he : Covers (mat Z).range (targets p q k z) := fun _ hy => hc (mem_box.mpr hy)
  exact shifted _ (covers_good he) (fun _ => z) b (fun e =>
    (targets_le.mp (le_refl (targets p q k z)) _ (h e) _ (iid_positive.mp hb e)))

theorem success_lower [NeZero n] (p : Dist (G →+ F)) (q : Dist F) (k m : ℕ) (z : G) :
    1 - chance (draws (iid p k) n m) (lacking (targets p q k z)) ≤
      success (iid p k) q n m := by
  rw [← chance_not,success_eq,chance]
  apply on_pos
  intro Z hZ
  by_cases he : lacking (targets p q k z) Z
  · rw [drop (not_not.mpr he)]
    exact chance_nn _ _
  rw [keep he,shifted_solution (z := z) (p := p)
    (fun e => iid_positive.mpr (supported_draws hZ e)) (not_not.mp he)]

theorem unconditioned_lower (p : Dist (G →+ F)) (q : Dist F) (hk : 3 ≤ k)
    (h : Density M t) {z : G} (ht : t < s) (hz : pressure (iid p k) (targets p q k z) s = 0) :
    Tendsto (fun n => success (iid p k) q (n+1) (M n)) atTop (𝓝 1) := by
  have he := full_coverage p hk h ht hz
  have hh := (show Tendsto _ _ _ from he).const_sub 1
  rw [sub_zero] at hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hh tendsto_const_nhds
    (fun _ => success_lower p q k _ z) (fun _ => chance_le _ _)

theorem below_threshold (hc : ∀ z, targets p q k z ≠ ⊥) (hk : 3 ≤ k)
    (h : Density M t) (ht : t < critical p q k) :
    Tendsto (fun n => satProb p q k (n+1) (M n)) atTop (𝓝 1) := by
  obtain ⟨z,hz⟩ := (critical_mem hc).2
  have he := unconditioned_lower p q hk h ht hz
  simp_rw [success_eq] at he
  exact gate_one _ h (φ := fun _ => rhsSuccess q) (fun _ _ => chance_le _ _) he

theorem above_threshold (hc : ∀ z, targets p q k z ≠ ⊥) (hk : 3 ≤ k)
    (h : Density M t) (ht : critical p q k < t) :
    Vanishes (fun n => satProb p q k (n+1) (M n)) := by
  have he := onset_failure hc hk h ht
  simp_rw [success_eq] at he
  exact gate_zero _ h (φ := fun _ => rhsSuccess q) (fun _ _ => chance_nn _ _) he

theorem always_solved [NeZero n] {z : G} (h : targets p q k z = ⊥) (m : ℕ) :
    satProb p q k n m = 1 := by
  unfold satProb experiment
  refine (eq_on_pos _ (g := fun _ => 1) ?_).trans (Dist.const _ _)
  intro Z hZ
  apply shifted_solution (p := p) (z := z)
  · intro e
    have hu := iid_positive.mp hZ e
    have hp : 0 < rowLaw (iid p k) n (Z e) := by
      unfold distinctRow given at hu
      split at hu
      · change 0 < rowLaw (iid p k) n (Z e) * mask _ / _ at hu
        by_contra! hh
        rw [le_antisymm hh (Dist.nn _ _),zero_mul,zero_div] at hu
        exact hu.false
      exact hu
    rw [rowLaw,Dist.prod_apply] at hp
    exact pos_of_mul_pos_left hp (Dist.nn _ _)
  intro y hy
  rw [h,mem_box] at hy
  have he : y = 0 := funext fun i => hy i
  rw [he];exact AddSubgroup.zero_mem _

end
end ModuleSAT

