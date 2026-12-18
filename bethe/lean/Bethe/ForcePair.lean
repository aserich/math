module
public import Bethe.Configuration

@[expose] public section
namespace Bethe.CM
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Bethe.GW

theorem uniform_real {A : Type} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    (p : A → Prop) :
    (equiprobable A).real {a | p a} =
      ((univ.filter p).card:ℝ) / (Fintype.card A:ℝ) := by
  rw [measureReal_def,equiprobable,smul_apply,smul_eq_mul,Measure.count_apply_finite _
      (Set.toFinite _),Set.Finite.toFinset_ofPred,ENNReal.toReal_mul,ENNReal.toReal_inv,
      ENNReal.toReal_natCast,ENNReal.toReal_natCast,div_eq_inv_mul]

namespace Config.Wire
variable {C : Config} (σ : C.Wire)

def swap (a b : C.Stub) : C.Wire := ⟨σ.put.trans (Equiv.swap a b)⟩

@[simp] theorem swap_twice (a b : C.Stub) : (σ.swap a b).swap a b = σ := by
  have he : ((σ.swap a b).swap a b).put = σ.put := by
    apply Equiv.ext;intro z
    simp [swap]
  exact congrArg Wire.mk he

theorem swap_mate {a b s : C.Stub} (ha : s ≠ a) (hb : s ≠ b) :
    (σ.swap a b).mate s = Equiv.swap a b (σ.mate s) := by
  simp only [mate,swap,Equiv.trans_apply,Equiv.symm_trans_apply,Equiv.symm_swap,
    Equiv.swap_apply_of_ne_of_ne ha hb]

/-- Force a pair and retain enough information to undo the switch. -/
def force (a b : C.Stub) := (σ.swap b (σ.mate a),σ.mate a)

theorem force_pair {a b : C.Stub} (h : a ≠ b) : (σ.force a b).1.mate a = b := by
  rw [force,swap_mate _ h (σ.mate_ne a).symm,Equiv.swap_apply_right]

theorem force_other {a b s t : C.Stub} (h : σ.mate s = t)
    (hsa : s ≠ a) (hsb : s ≠ b) (hta : t ≠ a) (htb : t ≠ b) :
    (σ.force a b).1.mate s = t := by
  have hn : s ≠ σ.mate a := fun e => hta (h.symm.trans (by rw [e,σ.mate_mate]))
  have hp : t ≠ σ.mate a := fun e => hsa (σ.mate_inj (h.trans e))
  rw [force,swap_mate _ hsb hn,h,Equiv.swap_apply_of_ne_of_ne htb hp]

theorem force_inj (a b : C.Stub) : Function.Injective (fun τ : C.Wire => τ.force a b) :=
  Function.LeftInverse.injective (g:=fun p => p.1.swap b p.2)
    (fun τ => τ.swap_twice b (τ.mate a))

end Config.Wire
end
end Bethe.CM
