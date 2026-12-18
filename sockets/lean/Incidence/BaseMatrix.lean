module
public import Incidence.ErasureBounds

@[expose] public section
open Sockets Selection OnePool Finset Filter Real Topology
noncomputable section
namespace Codes.BEC.AR4JA
open Codes.Density Codes.Density.Xor


abbrev Edge := Fin 15
abbrev V := Edge → ℕ
abbrev Point := Edge → ℝ

/-- The order is by check and then by bit, with multiplicities. -/
def v (i : Edge) : Fin 5 :=
  if i.val = 0 then 0 else if i.val < 6 ∨ i.val = 9 then 1
  else if i.val = 6 ∨ i.val = 10 ∨ i.val = 11 then 2
  else if i.val = 7 ∨ i.val = 12 then 3 else 4

def w (i : Edge) : Fin 3 := if i.val < 3 then 0 else if i.val < 9 then 1 else 2
def bits (a : Fin 5) : List Edge :=
  if a = 0 then [0] else if a = 1 then [1,2,3,4,5,9]
  else if a = 2 then [6,10,11] else if a = 3 then [7,12] else [8,13,14]
def checks (r : Fin 3) : List Edge :=
  if r = 0 then [0,1,2] else if r = 1 then [3,4,5,6,7,8] else [9,10,11,12,13,14]

theorem matrix : ∀ r : Fin 3, ∀ a : Fin 5, #(atCheck w r ∩ variableSet v a) =
    (![![1,2,0,0,0], ![0,3,1,1,1], ![0,1,2,1,2]] : Fin 3 → Fin 5 → ℕ) r a := by
  decide +kernel
theorem bits_def : ∀ a, (bits a).Nodup ∧ (bits a).toFinset = variableSet v a ∧
    (bits a).length ≤ 6 := by decide +kernel
theorem checks_def : ∀ r, (checks r).Nodup ∧ (checks r).toFinset = atCheck w r ∧
    (checks r).length ≤ 7 := by decide +kernel
theorem check_pos : ∀ i, 0 < ((checks (w i)).erase i).length := by decide +kernel

/-- The second column is punctured. -/
def noise (ε : ℝ) (a : Fin 5) := if a = 1 then 1 else ε
theorem noise_mem {ε} (he : ε ∈ Pr) : noise ε ∈ Cube 5 := by
  rw [cube_iff]
  intro a
  unfold noise
  split
  · exact ⟨zero_le_one,le_rfl⟩
  exact he

def T (ε : ℝ) := update v w (noise ε)
def G (ε : ℝ) := value v w (noise ε)
def F (ε : ℝ) := sSup (achievable v w (noise ε))
def MAP := sInf {ε ∈ Pr | 0 < F ε}

theorem formula {ε : ℝ} (he : ε ∈ Pr) :
    IsGreatest (achievable v w (noise ε)) (F ε) ∧
    Tendsto (fun n => MET.codeEntropy v w id (signals (noise_mem he)) n / log 2 * (5 / 4))
      atTop (𝓝 (F ε / 4)) := by
  obtain ⟨z,hz,hlim⟩ := erasure_formula v w (noise_mem he)
  rw [F,hz.csSup_eq]
  norm_num at hlim
  have hc : z / 4 = z / 5 * (5 / 4) := by ring
  rw [hc]
  exact ⟨hz,hlim.mul_const _⟩

end Codes.BEC.AR4JA
