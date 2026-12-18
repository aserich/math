module
public import Optimizers.Cloud

@[expose] public section
namespace Selection.Optimizers
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Dist Q}
  {W : (Fin k → Q) → ℝ} {L K : Rate Q} {μ ν : Trial Q} {v : Q → ℝ}
variable {N m : ℕ} {h δ s ε T z r opt : ℝ} {Ψ : Statistic Q}
variable {J : Type} [Fintype J] {V : J → Q → ℝ}

variable [DecidableEq Q] {θ : ℝ}
def sameColor (z : Config Q k) := ∀ i j, z i = z j
instance sameDec (z : Config Q k) : Decidable (sameColor z) :=
  inferInstanceAs (Decidable (∀ i j, z i = z j))

def table (Q : Type) [Fintype Q] [DecidableEq Q] (k : ℕ) (θ : ℝ) (z : Config Q k) :=
  1 + θ * ((Fintype.card Q:ℝ)^(k-1) * (if sameColor z then 1 else 0) - 1)

theorem exchange (Q : Type) [Fintype Q] [DecidableEq Q] (k : ℕ) (θ : ℝ) :
    Exchangeable (table Q k θ) := by
  intro e z
  have he : sameColor (e ∘ z) ↔ sameColor z := by simp [sameColor]
  simp only [table,he]

theorem same_mass (u : Fin k → Dist Q) (j : Fin k) (c : Q) :
    (joint (Function.update u j (atom c))).E (fun z => if sameColor z then 1 else 0) =
      ∏ i ∈ univ.erase j, u i c := by
  let z : Config Q k := fun _ => c
  rw [Dist.E,sum_eq_single z]
  · rw [ite_eq_left (by intro i h; rfl : sameColor z),mul_one,joint_apply,
        ← mul_prod_erase _ _ (mem_univ j),Function.update_self]
    simp only [z,atom_apply,ite_true,one_mul]
    exact prod_congr rfl fun i hi => by rw [Function.update_of_ne (mem_erase.mp hi).1]
  · intro y _ hy
    split_ifs with h
    · have hne : c ≠ y j := by
        intro he
        exact hy (funext fun i => (h i j).trans he.symm)
      rw [joint_apply,← mul_prod_erase _ _ (mem_univ j),Function.update_self,atom_apply,
        ite_eq_right hne,zero_mul,zero_mul]
    · ring
  · simp

theorem single (u : Fin k → Dist Q) (j : Fin k) (c : Q) :
    slice (table Q k θ) u j c =
      1 + θ * ((Fintype.card Q:ℝ)^(k-1) * (∏ i ∈ univ.erase j, u i c) - 1) := by
  rw [slice,multi_eq]
  unfold table
  rw [Dist.add,Dist.const,Dist.left,Dist.sub,Dist.left,Dist.const,same_mass]

end
end Selection.Optimizers
