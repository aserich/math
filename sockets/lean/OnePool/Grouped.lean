module
public import OnePool.Report
public import Sockets.EntropyBridge

@[expose] public section
namespace OnePool
open Sockets Selection Finset Real MeasureTheory Topology Filter
noncomputable section

variable {k n d m : ℕ} {a b c : ℝ} {I : Finset (Fin k)} {T : Type} [Fintype T]
  {P : Profile Bool Unit d m k}
  {q : Fin m → Selection.Dist T} {z : Fin m → T → ℝ}

def atCheck (w : Fin k → Fin m) (r : Fin m) := univ.filter (fun j => w j = r)

@[simp] theorem check_mem {w : Fin k → Fin m} {i : Fin k} {r : Fin m} :
    i ∈ atCheck w r ↔ w i = r := by simp [atCheck]

theorem localized (w : Fin k → Fin m) (q : Fin m → Selection.Dist T) (z : Fin m → T → ℝ) :
    Localized w fun r => report (wordSign (atCheck w r)) (q r) (z r) := by
  intro r f g he
  refine ((q r).prod fair).eq fun u => he _ ?_
  intro x y h
  have ha : wordSign (atCheck w r) x = wordSign (atCheck w r) y :=
    prod_congr rfl fun i hi => congrArg bit (h i (check_mem.mp hi))
  simp only [likelihood,ha]

def common (k : ℕ) (x : Belief) : Fin k → Belief := fun _ => x

theorem single {tag : Fin k → Unit} {μ : Fin k → Belief} (h : Aligned tag μ) :
    ∃ x, μ = common k x := by
  by_cases hk : Nonempty (Fin k)
  · obtain ⟨i⟩ := hk
    exact ⟨μ i,funext fun j => h j i rfl⟩
  exact ⟨pureLaw fair, funext fun j => (hk ⟨j⟩).elim⟩

theorem grouped (l : P.Good b) (hz : ∀ i t, |z i t| ≤ 1)
    (hp : ∀ i, P.fac i = report (wordSign (atCheck P.check i)) (q i) (z i)) :
    Tangent P.model.factor P.tag := by
  intro μ ν hm hn
  obtain ⟨x,rfl⟩ := single hm
  obtain ⟨y,rfl⟩ := single hn
  have hh (μ) : H P.model.factor μ = ∑ r, H (P.fac r) μ := l.split μ
  simp only [hh,hp,common]
  rw [sum_comm,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun r _ => check_tangent _ _ (hz r) x y

theorem selected [NeZero d] (l : P.Good b) (ht : Tangent P.model.factor P.tag) :
    ∃ x : Belief, P.step 1 (common k x) = common k x ∧
      (∀ y : Belief, P.value 1 (common k y) ≤ P.value 1 (common k x)) ∧
      Tendsto P.posteriorEntropy atTop (𝓝 (P.offset 1 + P.value 1 (common k x))) := by
  have h1 : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  obtain ⟨μ,he,ha,hm,_⟩ := unrestricted l.ready ht
  obtain ⟨x,rfl⟩ := single ha
  rw [l.recursion h1] at he
  have hu (ν : Fin k → Belief) (hn : Aligned P.tag ν) :
      P.value 1 ν ≤ P.value 1 (common k x) := by
    have hh := hm ν hn
    rw [l.objective h1,l.objective h1] at hh
    exact div_le_div_of_nonneg_right hh (by positivity)
  refine ⟨x,he,fun _ => hu _ (fun _ _ _ => rfl),?_⟩
  obtain ⟨C,hC,_,hy⟩ := l.uncertainty_formula
  obtain ⟨ν,hν,hc,hb⟩ := hC 1 h1
  have hf := (l.identity_iff h1).mp hν
  have hv := hb _ ((l.identity_iff h1).mpr he)
  rw [l.entropy_value h1 hf] at hc
  rw [l.entropy_value h1 he] at hv
  have hn : Aligned P.tag ν := by
    intro i j h
    rw [← hf]
    exact P.step_equal 1 ν h
  rwa [le_antisymm hv (by linarith [hu ν hn])]


end
end OnePool
