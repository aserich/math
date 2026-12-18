module
public import Bethe.Original

@[expose] public section
namespace Bethe.CM
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Bethe.GW

/-- A deterministic degree sequence with an even number of stubs.
An edge label carries two ordered places, each filled by one stub. -/
structure Config where
  V : Type
  E : Type
  [fv : Fintype V]
  [fe : Fintype E]
  [nv : Nonempty V]
  deg : V → ℕ
  even : ∑ v, deg v = 2 * Fintype.card E

attribute [instance] Config.fv Config.fe Config.nv

namespace Config
variable (C : Config)

abbrev Stub := Σ v : C.V, Fin (C.deg v)
abbrev Place := C.E × Bool
abbrev size : ℝ := Fintype.card C.V
abbrev total : ℝ := Fintype.card C.Stub
abbrev average := C.total / C.size
def count (d : ℕ) := (univ.filter (fun v => C.deg v = d)).card
def freq (d : ℕ) := C.count d / C.size

theorem size_pos : 0 < C.size := by exact_mod_cast Fintype.card_pos (α:=C.V)
theorem total_nat : Fintype.card C.Stub = 2 * Fintype.card C.E := by
  simp only [Stub,Fintype.card_sigma,Fintype.card_fin,C.even]
theorem total_eq : C.total = 2 * (Fintype.card C.E:ℝ) := by exact_mod_cast C.total_nat
theorem total_sum : C.total = ∑ v, (C.deg v:ℝ) := by
  simp only [total,Stub,Fintype.card_sigma,Fintype.card_fin,Nat.cast_sum]

instance meas : MeasurableSpace C.V := ⊤
instance disc : DiscreteMeasurableSpace C.V := ⟨fun _ => trivial⟩
instance sing : MeasurableSingletonClass C.V := ⟨fun _ => trivial⟩

/-- Uniform law on these bijections gives the configuration model,
with loops and parallel edges retained. -/
structure Wire where
  put : C.Place ≃ C.Stub

instance fw : Fintype C.Wire := Fintype.ofEquiv (C.Place ≃ C.Stub)
  ⟨Wire.mk,Wire.put,fun _ => rfl,fun _ => rfl⟩

instance nw : Nonempty C.Wire :=
  ⟨⟨Fintype.equivOfCardEq (by rw [C.total_nat];simp [Place,mul_comm])⟩⟩

instance mw : MeasurableSpace C.Wire := ⊤
instance dw : DiscreteMeasurableSpace C.Wire := ⟨fun _ => trivial⟩
instance sw : MeasurableSingletonClass C.Wire := ⟨fun _ => trivial⟩

end Config

open Config
variable {C : Config}

def flipSide (z : C.Place) : C.Place := (z.1,!z.2)

namespace Config.Wire
variable (σ : C.Wire)

abbrev graph : Graph where
  V := C.V
  E := C.E
  left e := (σ.put (e,true)).1
  right e := (σ.put (e,false)).1

def mate (s : C.Stub) := σ.put (flipSide (C:=C) (σ.put.symm s))
def edge (s : C.Stub) := (σ.put.symm s).1

@[simp] theorem mate_mate (s : C.Stub) : σ.mate (σ.mate s) = s := by
  simp [mate,flipSide]
@[simp] theorem edge_mate (s : C.Stub) : σ.edge (σ.mate s) = σ.edge s := by
  simp [edge,mate,flipSide]

theorem mate_inj : Function.Injective σ.mate := Function.LeftInverse.injective σ.mate_mate

theorem mate_ne (s : C.Stub) : σ.mate s ≠ s := by
  intro h
  have he := congrArg σ.put.symm h
  rw [mate,σ.put.symm_apply_apply] at he
  exact (Bool.not_eq_self _).mp (congrArg Prod.snd he)

theorem edge_cases {s t : C.Stub} (h : σ.edge s = σ.edge t) : s = t ∨ σ.mate s = t := by
  unfold edge at h
  unfold mate
  rw [← σ.put.symm.injective.eq_iff (a:=s) (b:=t),
    ← σ.put.symm.injective.eq_iff (a:=σ.put _) (b:=t),σ.put.symm_apply_apply]
  generalize σ.put.symm s = a, σ.put.symm t = b at *
  obtain ⟨i,_|_⟩ := a <;> obtain ⟨j,_|_⟩ := b <;> simp_all [flipSide]

theorem src (z : C.Place) : σ.graph.src z = (σ.put z).1 := by
  obtain ⟨e,_|_⟩ := z <;> rfl

theorem src_stub (s : C.Stub) : σ.graph.src (σ.put.symm s) = s.1 := by
  rw [σ.src,σ.put.apply_symm_apply]

theorem dst_stub (s : C.Stub) : σ.graph.dst (σ.put.symm s) = (σ.mate s).1 := by
  rw [← Graph.src_rev (G:=σ.graph),σ.src];rfl

end Config.Wire
end
end Bethe.CM
