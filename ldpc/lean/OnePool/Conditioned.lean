import OnePool.Converging
import OnePool.Lifted
open Real Selection Sockets OnePool MeasureTheory Finset Filter Topology
open Codes.Channel Codes.Coding
noncomputable section
namespace Codes.Density

variable {A R : Type} [Fintype A] [Fintype R] {V : A → ℕ} {K : R → ℕ}
variable {L : A → Rate Bool} (h : ∀ a, Block (L a) 2)
  (hs : ∀ a, Invariant complement (L a))
  {D : ℕ → Lists V K} {C : Counts V K}


namespace Lists
variable (F : Lists V K)

theorem mass (s : ℕ) (hN : let b := maxArity V K
    2*(b*b+b*b)+4*b+1 ≤ s * F.k) :
    exp (-4*(maxArity V K:ℝ)^2) * Fintype.card (Design s (fun _ : Fin F.k => ())) ≤
      ((Simple.simple (fun _ : Fin F.k => ()) F.v F.w s).card:ℝ) := by
  let b := maxArity V K
  have hv (i) : (atCheck F.v i).card ≤ b := by
    rw [F.vl]
    exact (le_sup (mem_univ _)).trans (Nat.le_add_right _ _)
  have hw (i) : (atCheck F.w i).card ≤ b := by
    rw [F.wl]
    exact (le_sup (mem_univ _)).trans (Nat.le_add_left _ _)
  have hn : 2*(b*b+b*b)+4*b+1 ≤ Fintype.card (Wire s F.k) := by
    simpa only [Wire,Fintype.card_prod,Fintype.card_fin] using hN
  apply (Wiring.positive _ _ (Wiring.sizes hv s) (Wiring.sizes hw s) hn).trans
  apply Nat.cast_le.mpr
  apply card_le_card
  intro e he
  exact mem_filter.mpr ⟨mem_univ _,(Wiring.simple_iff F.v F.w e).mp he⟩

omit [Fintype A] [Fintype R] in
theorem changes (h : ∀ a, Block (L a) 2) (hs : ∀ a, Invariant complement (L a)) (s : ℕ) :
    SwapBound (givenWiring (n:=s) (F.profile L)) 32 := by
  have e (P : Profile Bool Unit F.d F.m F.k) (hh : Binary P 2) :
      givenWiring (n:=s) P = Simple.onWire P.model := funext fun _ => (Simple.at_code hh _).symm
  rw [e _ (F.binary h hs),← F.profile_eq h]
  exact Wiring.conditional_bound (F.packet h) s

theorem finite_gap (h : ∀ a, Block (L a) 2) (hs : ∀ a, Invariant complement (L a))
    (s : ℕ) (hN : let b := maxArity V K
    2*(b*b+b*b)+4*b+1 ≤ s * F.k) :
    exp (-4*(maxArity V K:ℝ)^2) *
      (Simple.average (Simple.simple (fun _ : Fin F.k => ()) F.v F.w s)
        (givenWiring (F.profile L)) -
        (wireLaw s (fun _ : Fin F.k => ())).E (givenWiring (F.profile L))) ^ 2 ≤
        (s:ℝ)*F.k*32^2 := by
  have he := (Simple.conditional (exp_pos _) (F.mass s hN)
    (givenWiring (F.profile L))).trans (F.changes h hs s).variance
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.cast_mul] at he
  exact he
end Lists

namespace Growth
include h hs
theorem conditioned_error (g : Growth D C) (s : ℕ → ℕ) (hs' : ∀ i, 0 < s i) :
    Tendsto (fun n => (D n).conditioned L (s n) -
      codeEntropy ((D n).profile L) (s n)) atTop (𝓝 0) := by
  let b := maxArity V K
  let c := exp (-4*(b:ℝ)^2)
  have hc : 0 < c := exp_pos _
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [(kLimit g).eventually (eventually_ge_atTop ((2*(b*b+b*b)+4*b+1:ℕ):ℝ)),
    g.1.eventually (eventually_gt_atTop ((b:ℝ)*32^2/(c*ε^2)))] with n hn hd
  let F := D n
  have hn' : 2*(b*b+b*b)+4*b+1 ≤ s n * F.k :=
    le_trans (Nat.cast_le (α:=ℝ) |>.mp hn) (Nat.le_mul_of_pos_left _ (hs' _))
  have hv := F.finite_gap h hs (s n) hn'
  have hn0 : 0 < (s n:ℝ) := Nat.cast_pos.mpr (hs' _)
  have hd0 : 0 < (F.d:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hh : (b:ℝ)*32^2 < (s n:ℝ) * F.d * (c*ε^2) :=
    ((div_lt_iff₀ (by positivity)).mp hd).trans_le
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hd0.le (by exact_mod_cast hs' n))
        (by positivity))
  rw [Real.dist_eq,sub_zero]
  let T := fun _ : Fin F.k => ()
  let f := givenWiring (n:=s n) (F.profile L)
  change |Simple.average (Simple.simple T F.v F.w (s n)) f / s n / F.d -
    (wireLaw (s n) T).E f / s n / F.d| < _
  rw [← sub_div,← sub_div,abs_div,abs_div,abs_of_pos hd0,abs_of_pos hn0,
    div_lt_iff₀ hd0,div_lt_iff₀ hn0]
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [sq_abs]
  apply lt_of_mul_lt_mul_left _ hc.le
  refine hv.trans_lt ?_
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (k_bound F) hn0.le)
    (sq_nonneg (32:ℝ))
  exact h1.trans_lt ((show _ < _ from (by
    convert mul_lt_mul_of_pos_left hh (mul_pos hn0 hd0) using 1 <;> unfold b at * <;> ring)))

end Growth

namespace Growth
variable {Y : Type} [MeasurableSpace Y]
variable (W : A → Bool → Measure Y) [∀ i x, IsProbabilityMeasure (W i x)]

/-- Conditioning on the graph being simple preserves the limit for
general BMS observations, with bounded degrees and moving proportions. -/
theorem simple_error (g : Growth D C) (hW : ∀ i, Sym (W i))
    (s : ℕ → ℕ) (hpos : ∀ i, 0 < s i) :
    Tendsto (fun n => (D n).conditioned (exactObs W) (s n) -
      codeEntropy ((D n).profile (exactObs W)) (s n)) atTop (𝓝 0) := by
  have ha := match_uniform W D s
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hp : 0 < ε/3 := by positivity
  obtain ⟨r,hc,hv⟩ := ((Metric.tendstoUniformly_iff.mp ha.2 _ hp).and
    (Metric.tendstoUniformly_iff.mp ha.1 _ hp)).exists
  have hf := conditioned_error (approx_ok W r) (fun i => invariant _ (hW i) r) g s hpos
  filter_upwards [Metric.tendsto_nhds.mp hf _ hp] with i hi
  rw [Real.dist_eq,sub_zero] at hi ⊢
  specialize hc i
  specialize hv i
  rw [Real.dist_eq] at hc hv
  exact abs_lt.mpr ⟨by linarith [(abs_lt.mp hi).1,(abs_lt.mp hc).1,(abs_lt.mp hv).2],
    by linarith [(abs_lt.mp hi).2,(abs_lt.mp hc).2,(abs_lt.mp hv).1]⟩

theorem bounded_lists (g : Growth D C) (hW : ∀ i, Sym (W i)) :
    let P := C.data
    let L := exactObs W
    ∃ x, SymmetricLaw x ∧ P.B L x = x ∧
      (∀ y, P.bethe L y / log 2 ≤ P.bethe L x / log 2) ∧
      ∀ s : ℕ → ℕ, (∀ n, 0 < s n) →
        Tendsto (fun n => codeEntropy ((D n).profile L) (s n) / log 2)
          atTop (𝓝 (P.bethe L x / log 2)) ∧
        Tendsto (fun n => (D n).conditioned L (s n) / log 2)
          atTop (𝓝 (P.bethe L x / log 2)) := by
  obtain ⟨x,hx,hb,hm,hl⟩ := bms W g hW
  refine ⟨x,hx,hb,fun y => div_le_div_of_nonneg_right (hm y)
    (log_nonneg (by norm_num)),fun s hp => ⟨(hl s hp).div_const _,?_⟩⟩
  have hh := (simple_error W g hW s hp).add (hl s hp)
  simp only [sub_add_cancel,zero_add] at hh
  exact hh.div_const _
end Growth
end Codes.Density
