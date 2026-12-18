module
public import Sockets.TypedShift

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q Y : Type} [Fintype Q] [DecidableEq Y] {k d m n : ℕ} {a b c h t : ℝ}
  {P : Profile Q Y d m k} {μ ν : Fin k → Trial Q} {i j : Fin k}

variable {S : Type} [Fintype S] {M : Model S Q k} {C : ℝ → ℝ}

/-- The optimizer can change discontinuously. Only its value is followed. -/
theorem Sound.saturate (l : Sound M b)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, Maximum M (stage Q k t) (C t)) :
    Tendsto C (𝓝[<] 1) (𝓝 (C 1)) := by
  obtain ⟨R,hR,hr⟩ := phi_cap b
  have ho := h 1 ⟨zero_le_one,le_rfl⟩
  apply Metric.tendsto_nhdsWithin_nhds.mpr
  intro ε he
  obtain ⟨Ψ,hΨ,η,hη,hc⟩ := close_capacity l ho (show 0 < ε/2 by positivity)
  refine ⟨min η (ε/R),lt_min hη.1 (by positivity),?_⟩
  intro t ht hs
  have ht1 : t ≤ 1 := le_of_lt ht
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr ht1),lt_min_iff] at hs
  have htη : t ∈ Set.Icc (1-η) 1 := ⟨by linarith [hs.1],ht1⟩
  have ht0 : t ∈ Set.Icc (0:ℝ) 1 := ⟨(sub_nonneg.mpr hη.2).trans htη.1,ht1⟩
  obtain ⟨ν,hν,hj⟩ := saturation l ho ht0 hr
  have hx := (h t ht0).le hν
  obtain ⟨μ,hμ,hf,_⟩ := h t ht0
  have hu := hc t htη μ
  rw [insertion_eq,hμ,hΨ.cancel,hf] at hu
  rw [Real.dist_eq,abs_lt]
  exact ⟨by linarith [(lt_div_iff₀ hR).mp hs.2],
    by linarith [mul_nonneg (sub_nonneg.mpr ht1) (H_bounds l.fac hr μ).1]⟩

theorem Sound.capacity (l : Sound M b) :
    ∃ C : ℝ → ℝ, (∀ t ∈ Set.Icc (0:ℝ) 1, Maximum M (stage Q k t) (C t)) ∧
      Tendsto C (𝓝[<] 1) (𝓝 (C 1)) := by
  classical
  have he (t : ℝ) : ∃ c, t ∈ Set.Icc (0:ℝ) 1 → Maximum M (stage Q k t) c := by
    by_cases ht : t ∈ Set.Icc (0:ℝ) 1
    · obtain ⟨c,hc⟩ := l.maximum (stage_allowed Q k l.ge ht)
      exact ⟨c,fun _ => hc⟩
    exact ⟨0,fun h => (ht h).elim⟩
  choose C hC using he
  exact ⟨C,hC,l.saturate hC⟩

namespace Profile

def arity (P : Profile Q Y d m k) (r : Fin m) :=
  (univ.filter fun i => P.check i = r).card

omit [DecidableEq Y] in
theorem arity_charge (P : Profile Q Y d m k) (f : Fin m → ℝ) :
    (∑ j, f (P.check j)) - ∑ r, f r = ∑ r, ((P.arity r : ℝ)-1)*f r := by
  have he := sum_fiberwise univ P.check (fun j => f (P.check j))
  rw [← he,← sum_sub_distrib]
  refine sum_congr rfl fun r _ => ?_
  rw [sub_mul,one_mul]
  have hu : (∑ j ∈ univ.filter (fun j => P.check j = r), f (P.check j)) =
      ∑ _j ∈ univ.filter (fun j => P.check j = r), f r :=
    sum_congr rfl (fun _ h => congrArg f (mem_filter.mp h).2)
  rw [hu,sum_const,nsmul_eq_mul]
  rfl

theorem expansion (P : Profile Q Y d m k) (t : ℝ) (μ : Fin k → Trial Q) :
    P.value t μ = ((∑ i, gain (P.root t μ i) (P.prior i)) -
      t * ∑ r, ((P.arity r : ℝ)-1) * H (P.fac r) μ) / d := by
  rw [value,worth,P.arity_charge (fun r => H (P.fac r) μ)]

def Optimizes (P : Profile Q Y d m k) (t c : ℝ) :=
  ∃ μ, P.step t μ = μ ∧ P.value t μ = c ∧
    ∀ ν, P.step t ν = ν → P.value t ν ≤ c

theorem Good.optimal (l : P.Good b) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : Maximum P.model (stage Q k t) c) : P.Optimizes t (c/d) := by
  obtain ⟨μ,hμ,hj,hm⟩ := h
  simp only [l.recursion ht,l.objective ht] at hμ hj hm
  exact ⟨μ,hμ,congrArg (· / (d:ℝ)) hj,
    fun ν hν => div_le_div_of_nonneg_right (hm ν hν) (by positivity)⟩

/-- A fixed rational profile, along integer multiples n of one copy.
    Zeros in the channel tables and prior are admitted. -/
theorem Good.formula [NeZero d] [Nonempty Q] (l : P.Good b) :
    ∃ C : ℝ → ℝ, (∀ t ∈ Set.Icc (0:ℝ) 1, P.Optimizes t (C t)) ∧
      Tendsto C (𝓝[<] 1) (𝓝 (C 1)) ∧ Tendsto P.perVariable atTop (𝓝 (C 1)) := by
  obtain ⟨C,hC,hs⟩ := l.ready.sound.capacity
  exact ⟨fun t => C t / d,fun t ht => l.optimal ht (hC t ht),hs.div_const _,
    (l.ready.limit (hC 1 ⟨zero_le_one,le_rfl⟩)).div_const _⟩

end Profile

end
end Sockets

