module
public import Erasure.Winner

@[expose] public section
namespace OnePool.Erasure
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section

variable {x y a b c : ℝ} {n : ℕ}
variable {ε u v z : ℝ}

def bits36 (i : Fin 6) : Fin 2 := if i.val < 3 then 0 else 1

def checks (_ : Fin 6) : Fin 1 := 0

def data (h : ε ∈ Probability) := fun _ : Fin 2 => bec h

theorem three (i : Fin 2) : count bits36 i = 3 := by
  fin_cases i <;> decide

theorem six (i : Fin 1) : count checks i = 6 := by
  fin_cases i;decide

theorem regular_scalar (ε x : ℝ) :
    scalar bits36 checks (fun _ => ε) x = value ε x := by
  have he : missed checks x = response x := by
    simp only [missed,six,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,response]
    norm_num
  simp only [scalar,atBit,six,three,he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,value]
  push_cast
  ring

theorem regular_limit (he : ε ∈ Probability) :
    Tendsto (entropyBits bits36 checks (data he)) atTop (𝓝 (maximum ε)) := by
  obtain ⟨x,hx,hm,hl⟩ :=
    erasure bits36 checks (ε := fun _ => ε) (fun _ => he)
  simp_rw [regular_scalar] at hm hl
  have hh : value ε x = maximum ε := le_antisymm (best_max ε hx) (hm _ (best_mem ε))
  rwa [← hh]


end
end OnePool.Erasure
