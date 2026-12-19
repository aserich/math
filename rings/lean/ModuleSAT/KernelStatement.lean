module
public import ModuleSAT.Coupled

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

namespace Statement
open MeasureTheory
variable {G F : Type} [AddCommGroup G] [AddCommGroup F] [Finite G] [Finite F] {k n m : ℕ}

-- Marks are arbitrary probability vectors on ordered lists of homomorphisms.
-- There is no independence condition on maps within a row here.
def R (a : Mark G F k) (U : Fin k → AddSubgroup G) := ⨆ j, (U j).map (a j)
def without (a : Mark G F k) (U : Fin k → AddSubgroup G) (j : Fin k) :=
  R a (Function.update U j ⊥)

/-- The probability of containing a given subgroup after all incoming
    restrictions. This finite system completely specifies a fixed law. -/
def fixed (w : Marks G F k) (t : ℝ) (μ : Law G) :=
  ∀ S : AddSubgroup G, chance μ (fun U => S ≤ U) =
    exp (-(t * w.E (fun a => (iid μ k).E (fun U =>
      ∑ i, mask (¬S ≤ (without a U i).comap (a i))))))

def J (w : Marks G F k) (t : ℝ) (μ : Law G) :=
  μ.E hsize + t * (w.E (fun a => (iid μ k).E fun U =>
    ∑ i, (hsize (R a U) - hsize (without a U i))) -
    w.E (fun a => (iid μ k).E fun U => hsize (R a U)))

def kernelRate (Z : Batch G F k n m) :=
  log (Nat.card {x : Fin n → G // ∀ e, ∑ i, (Z e).1 i (x ((Z e).2 i)) = 0}) / n

-- For k > n the choice of law cannot affect any limit and we use unconditioned rows.
def sampleLaw (w : Marks G F k) (n : ℕ) [NeZero n] (m : ℕ) :=
  iid (given (w.prod (iid (Dist.uniform (Fin n)) k)) (fun r => Function.Injective r.2)) m

omit [Finite G] [Finite F] in
theorem rate_eq : (kernelRate (G := G) (F := F) (k := k) (n := n) (m := m)) = normalized := by
  funext Z
  let e : {x : Fin n → G // ∀ j, ∑ i, (Z j).1 i (x ((Z j).2 i)) = 0} ≃ homogeneous Z :=
    ⟨fun x => ⟨x.1,mem_hom.mpr x.2⟩,fun x => ⟨x.1,mem_hom.mp x.2⟩,fun _ => rfl,fun _ => rfl⟩
  rw [kernelRate,Nat.card_congr e];rfl

theorem fixed_iff (w : Marks G F k) {t : ℝ} (ht : 0 ≤ t) (ν : Law G) :
    fixed w t ν ↔ update w t 0 ν = ν := by
  have he (S) : alive S (update w t 0 ν) = exp (-(t * w.E (fun a => (iid ν k).E
      (fun U => ∑ i, mask (¬S ≤ (without a U i).comap (a i)))))) := by
    rw [← predict_eq w ht,predict,hazards,inbox_charge];rfl
  unfold fixed
  simp_rw [← he]
  exact ⟨fun hu => upper_ext (fun S => (hu S).symm),fun hu S => by rw [hu];rfl⟩

theorem J_eq (w : Marks G F k) {t : ℝ} (ν : Law G) (he : update w t 0 ν = ν) : J w t ν = score w t 0 ν := by
  rw [score,he,inbox_bill];rfl

theorem kernel_limit (w : Marks G F k) (M : ℕ → ℕ) {t : ℝ}
    (h : Tendsto (fun n => (M n:ℝ)/n) atTop (𝓝 t)) :
    ∃ μ, fixed w t μ ∧ (∀ ν, fixed w t ν → J w t ν ≤ J w t μ) ∧
      Tendsto (fun n => (sampleLaw w (n+1) (M n)).E kernelRate) atTop (𝓝 (J w t μ)) ∧
      Tendsto (fun n => (sampleLaw w (n+1) (M n)).E
        (fun Z => |kernelRate Z - J w t μ|)) atTop (𝓝 0) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (p : Measure Ω)
        (Z : ∀ n : ℕ, Ω → Batch G F k (n+1) (M n)),
        (∀ n E, p {x | E (Z n x)} = ENNReal.ofReal (chance (sampleLaw w (n+1) (M n)) E)) →
        ∀ᵐ x ∂p, Tendsto (fun n => kernelRate (Z n x)) atTop (𝓝 (J w t μ)) := by
  have ht := Density.nonneg h
  obtain ⟨μ,he,hb,hm⟩ := chosen w ht le_rfl
  refine ⟨μ,(fixed_iff w ht _).mpr he,fun ν hn => ?_,?_⟩
  · rw [J_eq w _ ((fixed_iff w ht _).mp hn),J_eq w _ he];exact hm _ ((fixed_iff w ht _).mp hn)
  simp only [J_eq w μ he,hb,rate_eq]
  exact ⟨experiment_mean w h,experiment_l1 w h,fun p Z => experiment_ae w h p Z⟩
end Statement

end
end ModuleSAT

