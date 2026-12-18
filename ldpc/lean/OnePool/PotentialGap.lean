module
public import OnePool.StrictSites

@[expose] public section
open Real Selection Sockets OnePool MeasureTheory Finset Filter Topology
noncomputable section
namespace Codes.Density

namespace Stability
local notation "m₂" => OnePool.moment
variable {x y : Belief} {L K : Rate Bool} {a b t : ℝ}

variable {A R : Type} [Fintype A] [Fintype R] (P : Scheme A R)

local notation "I" => Set.Icc (0:ℝ) 1

/-- Minus the entropy in bits, with the convention U(perfect) = 0 for
the degree lists in the threshold theorem. -/
def U (L : Rate Bool) (x : Belief) := -(P.bethe (fun _ => L) x / log 2)

/-- The infimum runs over symmetric densities outside the basin;
empty infima in EReal are positive infinity. -/
def gap (L : Rate Bool) : EReal :=
  sInf {y | ∃ x, SymmetricLaw x ∧ ¬ basin P L x ∧ y = (U P L x : EReal)}

def crossing (W : ℝ → Rate Bool) : ℝ := sSup {h ∈ I | 0 < gap P (W h)}

def stability (W : ℝ → Rate Bool) : ℝ :=
  sSup {h ∈ I | kappa P * bh (out fair (W h)) < 1}

def active (L : Rate Bool) : Prop := ∃ x, 0 < P.bethe (fun _ => L) x

theorem excluded (hL : Chan L a) (hv : ∀ i, 0 < P.v i)
    (hx : SymmetricLaw x) (hb : P.B (fun _ => L) x = x) (hg : 0 < gap P L) :
    P.bethe (fun _ => L) x ≤ 0 := by
  by_cases he : x = perfect
  · rw [he,perfect_value _ hL hv]
  have h : ¬ basin P L x := fun ht => he (tendsto_nhds_unique
    (show Tendsto (fun n => (P.B (fun _ => L))^[n] x) atTop (𝓝 x) from by
      simp only [Function.iterate_fixed hb]
      exact tendsto_const_nhds) ht)
  have hc : gap P L ≤ (U P L x : EReal) := sInf_le ⟨x,hx,h,rfl⟩
  have hh := EReal.coe_pos.mp (hg.trans_le hc)
  exact le_of_not_gt fun hpos => (neg_pos.mp hh).not_ge
    (div_nonneg hpos.le (Real.log_nonneg (by norm_num)))

/-- Strict negativity on all nonperfect trials implies a uniform gap
outside the basin when the perfect trial is locally attracting. -/
theorem compact_gap (hL : Chan L 2) (hv : ∀ i, 2 ≤ P.v i)
    (hs : ∀ z, SymmetricLaw (P.B (fun _ => L) z))
    (hl : kappa P * bh (out fair L) < 1)
    (h : ∀ z, 0 < bh z → P.bethe (fun _ => L) z < 0) : 0 < gap P L := by
  obtain ⟨ε,he,hε⟩ := neighborhood P hL hv hs hl
  let D := {x | ε ≤ bh x}
  have hd : IsCompact D := (isClosed_le continuous_const (av_ct af_ct)).isCompact
  have hout (z : Belief) (hz : SymmetricLaw z) (hn : ¬ basin P L z) :
      z ∈ D := (lt_of_not_ge (fun hu => hn (hε z hz hu))).le
  by_cases hn : D.Nonempty
  · obtain ⟨x,hx,hmax⟩ := hd.exists_isMaxOn hn
      (P.bethe_ct (fun _ => L) (fun _ => hL)).continuousOn
    have hu : 0 < U P L x := neg_pos.mpr
      (div_neg_of_neg_of_pos (h x (he.trans_le hx)) (Real.log_pos (by norm_num)))
    refine lt_of_lt_of_le (EReal.coe_pos.mpr hu) (le_sInf ?_)
    rintro _ ⟨z,hz,hb,rfl⟩
    exact EReal.coe_le_coe_iff.mpr (neg_le_neg (div_le_div_of_nonneg_right
      (hmax (hout z hz hb)) (Real.log_nonneg (by norm_num))))
  · refine lt_of_lt_of_le (EReal.coe_pos.mpr (show (0:ℝ) < 1 by norm_num)) (le_sInf ?_)
    rintro _ ⟨z,hz,hb,_⟩
    exact (hn ⟨z,hout z hz hb⟩).elim


structure Path (W : ℝ → Rate Bool) : Prop where
  rows : ∀ i, 0 < P.j i
  columns : ∀ i, 2 ≤ P.v i
  rate : 0 < designRate P
  channel : ∀ h ∈ I, Chan (W h) 2
  param : ∀ h ∈ I, remaining fair (W h) = h * log 2
  ordered : ∀ h ∈ I, ∀ t ∈ I, h ≤ t → Finer (W t) (W h)
  invariant : ∀ h ∈ I, ∀ z, SymmetricLaw (P.B (fun _ => W h) z)
  selected : ∀ h ∈ I, ∃ z, SymmetricLaw z ∧ P.B (fun _ => W h) z = z ∧
    ∀ x, P.bethe (fun _ => W h) x ≤ P.bethe (fun _ => W h) z

variable {P} {W : ℝ → Rate Bool} {h s : ℝ}
namespace Path
theorem different (g : Path P W) (hh : h ∈ I) (hs : s ∈ I) (lt : h < s) :
    remaining fair (W s) ≠ remaining fair (W h) := by
  rw [g.param s hs,g.param h hh]
  exact (mul_lt_mul_of_pos_right lt (Real.log_pos (by norm_num))).ne'

theorem strict (g : Path P W) (hh : h ∈ I) (hs : s ∈ I) (lt : h < s)
    (hx : 0 < bh x) :
    P.bethe (fun _ => W h) x < P.bethe (fun _ => W s) x :=
  strict_sites P (g.channel s hs) (g.channel h hh) (g.ordered h hh s hs lt.le)
    (g.different hh hs lt) g.rows hx

theorem end_active (g : Path P W) : active P (W 1) := by
  have he : (1:ℝ) ∈ I := by simp
  refine ⟨pureLaw fair,?_⟩
  rw [all_erased P (g.channel 1 he) g.rows ((g.param 1 he).trans (one_mul _))]
  exact mul_pos g.rate (Real.log_pos (by norm_num))

theorem gap_le (g : Path P W) (hh : h ∈ I) (hp : active P (W h)) :
    crossing P W ≤ h := by
  apply Real.sSup_le _ hh.1
  rintro t ⟨ht,hg⟩
  by_contra! hlt
  obtain ⟨x,hx,_,hm⟩ := g.selected h hh
  obtain ⟨y,hy,hb,hr⟩ := g.selected t ht
  obtain ⟨u,hu⟩ := hp
  have hv : ∀ i, 0 < P.v i := fun i => lt_of_lt_of_le (by norm_num) (g.columns i)
  have hc := hu.trans_le (hm u)
  have hp' : 0 < bh x := by
    refine lt_of_le_of_ne (bh_range _).1 fun he => ?_
    rw [unique_perfect hx he.symm,perfect_value _ (g.channel h hh) hv] at hc
    exact hc.false
  have hn := excluded P (g.channel t ht) hv hy hb hg
  exact ((hc.trans (g.strict hh ht hlt hp')).trans_le (hr x)).not_ge hn

/-- If there is no profitable trial at s, then every lower noise h has
a positive energy gap. In particular no regularity of the optimizer at
the threshold is needed. -/
theorem earlier (g : Path P W) (hh : h ∈ I) (hs : s ∈ I) (lt : h < s)
    (hn : ¬ active P (W s)) : 0 < gap P (W h) := by
  have hu : kappa P * bh (out fair (W s)) ≤ 1 :=
    le_of_not_gt fun h' => hn (unstable P (g.channel s hs) h')
  have hk : kappa P * bh (out fair (W h)) < 1 := by
    rcases (mul_nonneg (two_nn P) (rho_nn P) : 0 ≤ kappa P).eq_or_lt with he|he
    · rw [kappa,← he]; norm_num
    refine lt_of_lt_of_le (mul_lt_mul_of_pos_left ?_ he) hu
    exact strict_degradation (g.channel s hs) (g.channel h hh) (g.ordered h hh s hs lt.le)
      (g.different hh hs lt)
  apply compact_gap P (g.channel _ hh) g.columns (g.invariant _ hh) hk
  intro z hz
  exact lt_of_lt_of_le (g.strict hh hs lt hz) (le_of_not_gt fun hc => hn ⟨z,hc⟩)

theorem gap_mem (W : ℝ → Rate Bool) (P : Scheme A R) : crossing P W ∈ I :=
  ⟨Real.sSup_nonneg fun _ ha => ha.1.1,Real.sSup_le (fun _ ha => ha.1.2) zero_le_one⟩

theorem is_active (g : Path P W) (hs : s ∈ I) (hlt : crossing P W < s) :
    active P (W s) := by
  by_contra hn
  obtain ⟨u,hu,hv⟩ := exists_between hlt
  have hm : u ∈ I := ⟨(gap_mem W P).1.trans hu.le,hv.le.trans hs.2⟩
  exact hu.not_ge (le_csSup (s:={h ∈ I | 0 < gap P (W h)})
    ⟨1,fun _ hh => hh.1.2⟩ ⟨hm,g.earlier hm hs hv hn⟩)

theorem is_gapped (g : Path P W) (hh : h ∈ I) (hlt : h < crossing P W) :
    0 < gap P (W h) := by
  obtain ⟨s,hv,hu⟩ := exists_between hlt
  have hm : s ∈ I := ⟨hh.1.trans hv.le,hu.le.trans (gap_mem W P).2⟩
  exact g.earlier hh hm hv (fun ha => hu.not_ge (g.gap_le hm ha))
end Path
end Stability
end Codes.Density
