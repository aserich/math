module
public import Bethe.VisibleApprox

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Bethe.Tree
open Labels
variable {T S : Tree} {D E : Scope} {r s k d i j n : ℕ} {a c W ε : ℝ} {x y : T.V × Ω}

variable {u v : T.Question r} {s₁ s₂ : Set (T.Question r)} {g : T.Question r → ℝ}
/-- Approximating from above keeps the event U ≤ p stable even
when U = p. No conditional independence assertion is needed. -/
def Above (f : ℕ → ℝ) (p : ℝ) := Tendsto f atTop (𝓝 p) ∧ ∀ᶠ n in atTop, p ≤ f n

theorem Above.opened {f : ℕ → ℝ} {p : ℝ} (h : Above f p) (z : ℝ) :
    ∀ᶠ n in atTop, z ≤ f n ↔ z ≤ p := by
  rcases le_or_gt z p with hz|hz
  · exact h.2.mono fun _ he => iff_of_true (hz.trans he) hz
  exact (h.1.eventually (gt_mem_nhds hz)).mono fun _ he =>
    iff_of_false (not_le_of_gt he) hz.not_ge

theorem Above.const (p : ℝ) : Above (fun _ => p) p :=
  ⟨tendsto_const_nhds,Eventually.of_forall fun _ => le_rfl⟩

theorem Above.congr {f f' : ℕ → ℝ} {p : ℝ} (h : Above f p) (he : f =ᶠ[atTop] f') : Above f' p :=
  ⟨h.1.congr' he,(h.2.and he).mono fun _ e => e.1.trans_eq e.2⟩

namespace Tree.Question

def up (n : ℕ) (p : ℝ) := (⌈((n:ℝ)+1)*p⌉₊:ℝ)/((n:ℝ)+1)

theorem up_close (n : ℕ) {p : ℝ} (hp : UnitProb p) :
    p ≤ up n p ∧ up n p ≤ p+1/((n:ℝ)+1) := by
  have hn : 0 < (n:ℝ)+1 := by positivity
  unfold up
  rw [le_div_iff₀' hn,div_le_iff₀' hn,mul_add,mul_div_cancel₀ _ hn.ne']
  exact ⟨Nat.le_ceil _,(Nat.ceil_lt_add_one (mul_nonneg hn.le hp.1)).le⟩

theorem up_unit (n : ℕ) {p : ℝ} (hp : UnitProb p) : UnitProb (up n p) := by
  refine ⟨hp.1.trans (up_close n hp).1,?_⟩
  rw [up,div_le_iff₀ (by positivity),one_mul]
  have hh : ⌈((n:ℝ)+1)*p⌉₊ ≤ n+1 :=
    Nat.ceil_le.mpr (by push_cast;exact mul_le_of_le_one_right (by positivity) hp.2)
  exact_mod_cast hh

theorem up_limit {p : ℝ} (hp : UnitProb p) : Above (fun n => up n p) p := by
  have ht : Tendsto (fun n : ℕ => p + 1/((n:ℝ)+1)) atTop (𝓝 p) := by
    simpa using (tendsto_const_nhds (x:=p)).add tendsto_one_div_add_atTop_nhds_zero_nat
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n => (up_close n hp).1) (fun n => (up_close n hp).2),
    Eventually.of_forall (fun n => (up_close n hp).1)⟩

theorem up_finite (n : ℕ) (hu : ∀ u, UnitProb (g u)) :
    (Set.range (fun u => up n (g u))).Finite := by
  refine ((range (n+2)).finite_toSet.image (fun i : ℕ => (i:ℝ)/((n:ℝ)+1))).subset ?_
  rintro _ ⟨u,rfl⟩
  have hh : ⌈((n:ℝ)+1)*g u⌉₊ ≤ n+1 :=
    Nat.ceil_le.mpr (by push_cast;exact mul_le_of_le_one_right (by positivity) (hu u).2)
  exact ⟨_,mem_range.mpr (Nat.lt_succ_iff.mpr hh),rfl⟩

theorem approximate_all (hg : Measurable g) (hu : ∀ u, UnitProb (g u)) :
    ∃ B : ℕ → Plan, (∀ n, (B n).r = r) ∧
      ∀ᵐ u ∂survey T r, Above (fun n => u.signal (B n)) (g u) := by
  have hm (n : ℕ) : Measurable (fun u => up n (g u)) :=
    (meas_discrete (fun i : ℕ => (i:ℝ)) ((hg.const_mul _).nat_ceil)).div_const _
  have hb (n : ℕ) : 0 < (2:ℝ≥0∞)⁻¹ ^ n :=
    pos_of_ne_zero (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by norm_num)))
  choose B hr hh using fun n => approximate (μ:=survey T r) (hm n)
    (fun u => up_unit n (hu u)) (up_finite n hu) (hb n)
  refine ⟨B,hr,?_⟩
  have he := ae_eventually_notMem (μ:=survey T r)
    (s:=fun n => {u | u.signal (B n) ≠ up n (g u)})
    (ne_top_of_le_ne_top (by rw [ENNReal.tsum_geometric_two];norm_num) (tsum_le_tsum hh))
  filter_upwards [he] with u hu'
  exact (up_limit (hu u)).congr (hu'.mono fun _ h => (not_not.mp h).symm)

end Tree.Question

theorem Tree.Decision.Reads.approx {F : T.Decision} (h : F.Reads r) :
    ∃ B : ℕ → Plan, (∀ n, (B n).r = r) ∧ ∀ᵐ x ∂T.seeds.μ,
      ∀ i ∈ T.ports x.1, Above (fun n => (B n).prob T.random x i) (F.p x i) := by
  obtain ⟨g,hg,hu,he⟩ := h
  obtain ⟨B,hr,hh⟩ := Question.approximate_all hg hu
  refine ⟨B,hr,?_⟩
  filter_upwards [Question.survey_all hh] with x hx i hi
  exact (he ⟨x,i⟩ hi) ▸ hx i

end
end Bethe
