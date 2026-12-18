module
public import Sockets.Support

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {k : ℕ} {a b d t s : ℝ} {μ ν : Fin k → Trial Q}
  {D E : Fin k → Rate Q} {p : Dist Q} {i j : Fin k} {Z : Type} [TopologicalSpace Z]

variable {S : Type} [Fintype S] {M : Model S Q k} {x y : Exposure Q k}

variable {ε c C : ℝ} {Ψ Φ : Fin k → (Fin k → Trial Q) → Dist Q → ℝ}

abbrev Tests (Q : Type) [Fintype Q] (k : ℕ) :=
  Fin k → (Fin k → Trial Q) → Dist Q → ℝ

def penaltySum (Ψ : Tests Q k) (μ ν : Fin k → Trial Q) :=
  ∑ i, av (ν i) (Ψ i μ)

structure Balanced (Ψ : Tests Q k) : Prop where
  ct : ∀ i, Continuous (Function.uncurry (Ψ i))
  cancel : ∀ μ, penaltySum Ψ μ μ = 0

theorem Balanced.atLaw (h : Balanced Ψ) (i : Fin k) (μ : Fin k → Trial Q) :
    Continuous (Ψ i μ) :=
  (h.ct i).comp (continuous_const.prodMk continuous_id)

theorem Balanced.vary (h : Balanced Ψ) {u v : Z → Fin k → Trial Q} (hu : Continuous u)
    (hv : Continuous v) : Continuous fun z => penaltySum Ψ (u z) (v z) :=
  continuous_finsetSum _ fun i _ =>
    av_vary (f := fun z => Ψ i (u z)) ((continuous_apply i).comp hv)
      ((h.ct i).comp ((hu.comp continuous_fst).prodMk continuous_snd))

theorem zero_balanced : Balanced (0 : Tests Q k) :=
  ⟨fun _ => continuous_const,fun μ => by
    change (∑ i, av (μ i) (fun _ => 0)) = 0
    simp [av_const]⟩

theorem penalty_add (h : Balanced Ψ) (f : Balanced Φ) (μ ν : Fin k → Trial Q) :
    penaltySum (Ψ+Φ) μ ν = penaltySum Ψ μ ν + penaltySum Φ μ ν := by
  rw [penaltySum,penaltySum,penaltySum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => av_add _ (h.atLaw i μ) (f.atLaw i μ)

theorem Balanced.plus (h : Balanced Ψ) (f : Balanced Φ) : Balanced (Ψ+Φ) :=
  ⟨fun i => (h.ct i).add (f.ct i),fun μ => by
    rw [penalty_add h f,h.cancel,f.cancel,add_zero]⟩

variable {U : (Fin k → Trial Q) → Fin k → Trial Q} {g : Dist Q → ℝ}

def charge (U : (Fin k → Trial Q) → Fin k → Trial Q) (g : Dist Q → ℝ) (s : ℝ)
    (i : Fin k) : Tests Q k :=
  fun j μ p => if j=i then s*(av (μ i) g-av (U μ i) g)*(av (μ i) g-g p) else 0

theorem charge_eq (U : (Fin k → Trial Q) → Fin k → Trial Q) (hg : Continuous g) (s : ℝ)
    (i : Fin k) (μ ν : Fin k → Trial Q) :
    penaltySum (charge U g s i) μ ν =
      s*(av (μ i) g-av (U μ i) g)*(av (μ i) g-av (ν i) g) := by
  unfold charge
  rw [penaltySum,sum_eq_single i]
  · simp only [ite_true,av_left,av_sub _ continuous_const hg,av_const]
  · intro j _ hj
    simp [hj,av_const]
  exact fun hi => (hi (mem_univ _)).elim

theorem charge_balanced (hu : Continuous U) (hg : Continuous g) (s : ℝ) (i : Fin k) :
    Balanced (charge U g s i) := by
  refine ⟨fun j => ?_,fun μ => by rw [charge_eq U hg,sub_self,mul_zero]⟩
  unfold charge Function.uncurry
  by_cases h : j=i
  · have hc : Continuous fun u : (Fin k → Trial Q) × Dist Q => av (u.1 i) g :=
      (av_ct hg).comp ((continuous_apply i).comp continuous_fst)
    simp only [h,ite_true]
    exact (continuous_const.mul (hc.sub ((av_ct hg).comp ((continuous_apply i).comp
      (hu.comp continuous_fst))))).mul (hc.sub (hg.comp continuous_snd))
  simp only [h,ite_false]
  exact continuous_const

theorem penalty_witness {V : (Fin k → Trial Q) → ℝ} (hu : Continuous U) (hv : Continuous V)
    (hm : ∀ μ, U μ = μ → V μ ≤ c) (he : 0 < ε) :
    ∃ Ψ : Tests Q k, Balanced Ψ ∧ ∀ μ, V μ ≤ c + ε + penaltySum Ψ μ (U μ) := by
  let G := fun μ => V μ - (c+ε)
  let P := fun F : (Fin k → Trial Q) → ℝ => ∃ Ψ : Tests Q k, Balanced Ψ ∧
    F = fun μ => penaltySum Ψ μ (U μ)
  have hz : P (fun _ => 0) := by
    refine ⟨0,zero_balanced,funext fun μ => ?_⟩
    change 0 = ∑ i, av (U μ i) (fun _ => 0)
    simp [av_const]
  have ha (f g) (hf : P f) (hg : P g) : P (fun x => f x + g x) := by
    obtain ⟨Ψ,hΨ,rfl⟩ := hf
    obtain ⟨Φ,hΦ,rfl⟩ := hg
    exact ⟨_,hΨ.plus hΦ,funext fun μ => (penalty_add hΨ hΦ μ _).symm⟩
  suffices hh : ∃ f, P f ∧ ∀ μ, G μ ≤ f μ by
    obtain ⟨f,⟨Ψ,hΨ,rfl⟩,h⟩ := hh
    exact ⟨Ψ,hΨ,fun μ => sub_le_iff_le_add'.mp (h μ)⟩
  have hc : Continuous G := hv.sub continuous_const
  refine compact_majorant hc P hz ha fun μ hμ => ?_
  have hne : ∃ i, μ i ≠ U μ i := by
    by_contra! hh
    unfold G at hμ
    linarith [hm μ (funext hh).symm]
  obtain ⟨i,hi⟩ := hne
  obtain ⟨g,hg,hp⟩ := separate_av hi
  have hd : 0 < (av (μ i) g - av (U μ i) g)^2 := by rw [← sq_abs];positivity
  let m := (G μ+1) / (av (μ i) g - av (U μ i) g)^2
  have hm' : 0 < m := div_pos (by linarith) hd
  have hw := charge_balanced hu hg m i
  refine ⟨_,hw.vary continuous_id hu,fun x => ?_,⟨_,hw,rfl⟩,?_⟩
  · simp only [id_eq,charge_eq U hg,mul_assoc,← sq]
    exact mul_nonneg hm'.le (sq_nonneg _)
  simp only [id_eq,charge_eq U hg,mul_assoc,← sq]
  rw [show m * (av (μ i) g - av (U μ i) g)^2 = G μ + 1 from div_mul_cancel₀ _ hd.ne']
  exact lt_add_one _
end
end Sockets

