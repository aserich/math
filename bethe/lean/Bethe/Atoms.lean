module
public import Bethe.RootTests

@[expose] public section
namespace Bethe.CM
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Bethe.GW

def atom (T : Tree) (P : Paint) (r i : ℕ) := T.μ.real {v | T.code P r v = i}

theorem atom_unit (T : Tree) (P : Paint) (r i : ℕ) :
    atom T P r i ∈ Set.Icc (0:ℝ) 1 := ⟨measureReal_nonneg,measureReal_le_one⟩

namespace Config
variable (C : Config) {W c : ℝ} {D : Data W} (K : Fields D)

def seeing (hc : 0 < c) (P : Paint) (r i : ℕ) (ω : C.Sample W) :=
  {v | C.see hc P r v ω = i}

def density (hc : 0 < c) (P : Paint) (r i : ℕ) (ω : C.Sample W) :=
  (equiprobable C.V).real (C.seeing hc P r i ω)

def cyclic (r : ℕ) (ω : C.Sample W) := {v | ω.1.graph.Bad r v}

def cycleFraction (r : ℕ) (ω : C.Sample W) := (equiprobable C.V).real (C.cyclic r ω)

theorem density_atom (hc : 0 < c) (P : Paint) (r i : ℕ) (ω : C.Sample W) :
    C.density hc P r i ω = atom (C.model hc ω).unroll P r i := rfl

theorem bad_eq (r : ℕ) (ω : C.Sample W) :
    C.cycleFraction r ω = ω.1.graph.badN r / ω.1.graph.n := by
  rw [cycleFraction,cyclic,uniform_real]
  rfl

theorem seeing_meas (hc : 0 < c) (P : Paint) (r i : ℕ) (v : C.V) :
    MeasurableSet {ω : C.Sample W | v ∈ C.seeing hc P r i ω} :=
  measurableSet_eq_fun (C.see_meas hc P r v) measurable_const

theorem cyclic_meas (r : ℕ) (v : C.V) :
    MeasurableSet {ω : C.Sample W | v ∈ C.cyclic r ω} :=
  measurable_fst (show MeasurableSet {σ : C.Wire | σ.graph.Bad r v} from trivial)

theorem density_meas (hc : 0 < c) (P : Paint) (r i : ℕ) :
    Measurable (C.density (W:=W) hc P r i) := by
  have he (ω : C.Sample W) :
      C.density hc P r i ω = (∑ v, if C.see hc P r v ω = i then (1:ℝ) else 0) / C.size := by
    rw [density,seeing,uniform_real,← sum_filter]
    simp [size]
    congr 1;ext; simp
  simp_rw [funext he]
  apply Measurable.div_const
  exact Finset.measurable_fun_sum _ fun v _ => meas_discrete
    (fun j => if j = i then (1:ℝ) else 0) (C.see_meas hc P r v)

theorem cycle_meas (r : ℕ) :
    Measurable (C.cycleFraction (W:=W) r) :=
  by
    rw [funext (C.bad_eq (W:=W) r)]
    exact meas_discrete (fun σ : C.Wire => σ.graph.badN r / σ.graph.n) measurable_fst

end Config
end
end Bethe.CM
