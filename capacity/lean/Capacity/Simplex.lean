module

public import Capacity.Channel

/-! Compactness of the input simplex and continuity at zero entries. -/
@[expose] public section
namespace Capacity
open Real Finset Filter
open scoped Topology
noncomputable section

namespace FD

variable {A B : Type} [Fintype A] [Fintype B]
def simplex (A : Type) [Fintype A] : Set (A → ℝ) :=
  {u | ∀ a,u a ∈ Set.Icc (0:ℝ) 1} ∩ {u | ∑ a,u a = 1}

theorem compact (A : Type) [Fintype A] : IsCompact (simplex A) :=
  (isCompact_pi_infinite (fun _ ↦ isCompact_Icc)).inter_right
    (isClosed_eq (continuous_finsetSum univ fun a _ ↦ continuous_apply a) continuous_const)

theorem mem (p : FD A) : p.mass ∈ simplex A := ⟨fun a ↦ ⟨p.nn a,p.le_one a⟩,p.one⟩

theorem subseq (p : ℕ → FD A) :
    ∃ (q : FD A) (f : ℕ → ℕ), StrictMono f ∧
      Tendsto (fun n ↦ (p (f n)).mass) atTop (𝓝 q.mass) := by
  obtain ⟨u,h,f,hf,hu⟩ := (compact A).tendsto_subseq
    (x:=fun n ↦ (p n).mass) (fun n ↦ (p n).mem)
  exact ⟨⟨u,fun a ↦ (h.1 a).1,h.2⟩,f,hf,hu⟩

variable (k : A → FD B)
def outputMass (u : A → ℝ) (b : B) : ℝ := ∑ a,u a*k a b
def evalInfo (u : A → ℝ) :=
  -(∑ b,outputMass k u b * log (outputMass k u b) / log 2) - ∑ a,u a*(k a).ent

theorem eval_eq (p : FD A) : evalInfo k p.mass = p.pay k := by
  simp only [evalInfo,outputMass,pay,ent,E,bind_apply,lb,← mul_div_assoc]

theorem continuous_info : Continuous (evalInfo k) := by
  have hw (b : B) : Continuous (fun u ↦ outputMass k u b) :=
    continuous_finsetSum univ fun a _ ↦ (continuous_apply a).mul continuous_const
  exact (continuous_finsetSum univ fun b _ ↦
    (Real.continuous_mul_log.comp (hw b)).div_const _).neg.sub
    (continuous_finsetSum univ fun a _ ↦ (continuous_apply a).mul continuous_const)

theorem tendsto_pay {p : ℕ → FD A} {q : FD A}
    (h : Tendsto (fun n ↦ (p n).mass) atTop (𝓝 q.mass)) :
    Tendsto (fun n ↦ (p n).pay k) atTop (𝓝 (q.pay k)) := by
  simpa only [Function.comp_def,eval_eq] using ((continuous_info k).tendsto _).comp h

end FD

namespace Ch
variable {A : Type} [Fintype A] (W : Ch A)

def capacity := sSup (Set.range W.info)

theorem has_max [Nonempty A] :
    ∃ p : FD A,W.capacity = W.info p ∧ ∀ q : FD A,W.info q ≤ W.info p := by
  have hn : (FD.simplex A).Nonempty := ⟨_,(FD.unif A).mem⟩
  obtain ⟨u,hu,hm⟩ := (FD.compact A).exists_isMaxOn hn (FD.continuous_info W.law).continuousOn
  let p : FD A := ⟨u,fun a ↦ (hu.1 a).1,hu.2⟩
  have h (q : FD A) : W.info q ≤ W.info p := by
    change q.pay W.law ≤ p.pay W.law
    rw [← FD.eval_eq,← FD.eval_eq]
    exact hm q.mem
  refine ⟨p,?_,h⟩
  apply IsGreatest.csSup_eq
  exact ⟨⟨p,rfl⟩,by rintro x ⟨q,rfl⟩;exact h q⟩

end Ch
end
end Capacity

