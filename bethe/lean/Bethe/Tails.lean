module
public import Bethe.Sorting

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {T : Tree} {c W L s t : ℝ} {d k r n : ℕ} {x y : T.V → ℝ}


def block (X : ℕ → T.V → ℝ) (n k : ℕ) : T.V → ℝ :=
  Nat.rec (motive:=fun _ => ℕ → T.V → ℝ) X (fun _ Y j => X j ⊔ Y (j+1)) k n

def tops (X : ℕ → T.V → ℝ) (n : ℕ) (v : T.V) := ⨆ k, block (T:=T) X n k v
def upper (X : ℕ → T.V → ℝ) (v : T.V) := ⨅ n, tops (T:=T) X n v

variable {X : ℕ → T.V → ℝ}

theorem block_zero (X : ℕ → T.V → ℝ) (n : ℕ) : block (T:=T) X n 0 = X n := rfl
theorem block_succ (X : ℕ → T.V → ℝ) (n k : ℕ) :
    block (T:=T) X n (k+1) = X n ⊔ block (T:=T) X (n+1) k := rfl

theorem block_mono (X : ℕ → T.V → ℝ) (n : ℕ) (v : T.V) :
    Monotone (fun k => block (T:=T) X n k v) := by
  apply monotone_nat_of_le_succ
  intro k
  induction k generalizing n with
  | zero => exact le_sup_left (a:=X n v) (b:=X (n+1) v)
  | succ k ih => exact sup_le_sup_left (ih (n+1)) _

theorem block_trial (hX : ∀ n, T.Trial c (X n)) (n k : ℕ) : T.Trial c (block (T:=T) X n k) := by
  induction k generalizing n with
  | zero => exact hX n
  | succ k ih => exact (hX n).maximum (ih _)

theorem block_bdd (hX : ∀ n, T.Trial c (X n)) (n : ℕ) (v : T.V) :
    BddAbove (Set.range fun k => block (T:=T) X n k v) := by
  refine ⟨1,?_⟩
  rintro _ ⟨k,rfl⟩
  exact ((block_trial hX n k).ok v).2

theorem below_tops (hX : ∀ n, T.Trial c (X n)) (n : ℕ) (v : T.V) :
    X n v ≤ tops (T:=T) X n v := le_ciSup (block_bdd hX n v) 0

theorem block_lim (hX : ∀ n, T.Trial c (X n)) (n : ℕ) (v : T.V) :
    Tendsto (fun k => block (T:=T) X n k v) atTop (𝓝 (tops (T:=T) X n v)) :=
  tendsto_atTop_ciSup (block_mono (T:=T) X n v) (block_bdd hX n v)

theorem tops_trial (hX : ∀ n, T.Trial c (X n)) (n : ℕ) : T.Trial c (tops (T:=T) X n) :=
  ⟨Measurable.iSup (fun k => (block_trial hX n k).meas),fun v =>
    ⟨((hX n).ok v).1.trans (below_tops hX n v),ciSup_le fun k => ((block_trial hX n k).ok v).2⟩⟩

theorem tops_anti (hX : ∀ n, T.Trial c (X n)) (v : T.V) :
    Antitone (fun n => tops (T:=T) X n v) := by
  refine antitone_nat_of_succ_le fun n => ciSup_le fun k => ?_
  refine le_trans ?_ (le_ciSup (block_bdd hX n v) (k+1))
  rw [block_succ,Pi.sup_apply]
  exact le_sup_right

theorem tops_bdd (hX : ∀ n, T.Trial c (X n)) (v : T.V) :
    BddBelow (Set.range fun n => tops (T:=T) X n v) := by
  refine ⟨floorProb c,?_⟩
  rintro _ ⟨n,rfl⟩;exact ((tops_trial hX n).ok v).1

theorem tops_lim (hX : ∀ n, T.Trial c (X n)) (v : T.V) :
    Tendsto (fun n => tops (T:=T) X n v) atTop (𝓝 (upper (T:=T) X v)) :=
  tendsto_atTop_ciInf (tops_anti hX v) (tops_bdd hX v)

theorem upper_trial (hX : ∀ n, T.Trial c (X n)) : T.Trial c (upper (T:=T) X) :=
  ⟨Measurable.iInf (fun n => (tops_trial hX n).meas),fun v =>
    ⟨le_ciInf (fun n => ((tops_trial hX n).ok v).1),
      (ciInf_le (tops_bdd hX v) 0).trans ((tops_trial hX 0).ok v).2⟩⟩

end
end Bethe.Tree
