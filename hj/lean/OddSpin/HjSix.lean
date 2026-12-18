module

public import OddSpin.HjReduction

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped BigOperators NNReal

namespace OddSpin.HJ
noncomputable section

variable {N : ℕ} {b : ℝ}

/-- The two signs on the third axis are 0 and 5. -/
def strip (a : Fin 6) : Fin 5 := if h : a.val < 5 then ⟨a.val,h⟩ else 0
def read (s : Spins N) (i : Fin N) : Fin 6 :=
  if h : s.1 i = 0 then if s.2 (enumerate s.1 ⟨i,h⟩) then 0 else 5
  else (s.1 i).castSucc
def write (a : Fin N → Fin 6) : Spins N :=
  ⟨strip ∘ a,fun j => decide (a (loc (strip ∘ a) j) = 0)⟩

theorem strip_read (s : Spins N) (i : Fin N) :
    strip (read s i) = s.1 i := by
  unfold read
  split
  next h => split <;> rw [h] <;> decide
  next h => exact dite_eq_left (s.1 i).isLt

theorem read_write (a : Fin N → Fin 6) : read (write a) = a := by
  ext i : 1
  let c := strip ∘ a
  change (if h : c i = 0 then
    if decide (a (loc c (enumerate c ⟨i,h⟩)) = 0) then (0 : Fin 6) else 5
    else (c i).castSucc) = _
  split
  next h =>
    simp only [loc,Equiv.symm_apply_apply,decide_eq_true_eq]
    change strip (a i) = 0 at h
    generalize a i = u at *
    fin_cases u <;> simp [strip] at *
  next h =>
    change strip (a i) = 0 → False at h
    change (strip (a i)).castSucc = _
    generalize a i = u at *
    fin_cases u <;> simp [strip] at *

theorem read_injective : Function.Injective (read (N:=N)) := by
  rintro ⟨a,s⟩ ⟨c,t⟩ h
  have he : a = c := funext fun i => by
    change (⟨a,s⟩ : Spins N).1 i = (⟨c,t⟩ : Spins N).1 i
    rw [←strip_read,←strip_read _ i,h]
  subst c
  suffices s=t from congrArg (Sigma.mk a) this
  funext j
  have i := congrFun h (loc a j)
  have hj : a (loc a j) = 0 := ((enumerate a).symm j).property
  have hE : enumerate a ⟨loc a j,hj⟩ = j := (enumerate a).apply_symm_apply j
  simp only [read,hj,↓reduceDIte,hE] at i
  cases hs : s j <;> cases ht : t j <;> simp [hs,ht] at i ⊢

def sixEquiv (N : ℕ) : Spins N ≃ (Fin N → Fin 6) :=
  Equiv.ofBijective read ⟨read_injective,fun a => ⟨write a,read_write a⟩⟩

end
end OddSpin.HJ

