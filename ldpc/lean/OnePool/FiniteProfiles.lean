module
public import OnePool.FiniteStock

@[expose] public section
open Real Selection Sockets OnePool MeasureTheory Finset Filter Topology
noncomputable section
namespace Codes.Density

open Profiles
variable {A R : Type} [Fintype A] [Fintype R] {V : A → ℕ} {K : R → ℕ}
variable {L : A → Rate Bool} (h : ∀ a, Block (L a) 2)
  (hs : ∀ a, Invariant complement (L a))
  {D : ℕ → Lists V K} {C : Counts V K}

namespace Lists
omit [Fintype A] [Fintype R] in
theorem binary (D : Lists V K) (h : ∀ a, Block (L a) 2)
    (hs : ∀ a, Invariant complement (L a)) : Binary (D.profile L) 2 :=
  ⟨D.profile_eq h ▸ (D.packet h).good (by norm_num),fun _ => rfl,fun _ => rfl,fun i => hs _⟩

omit [Fintype A] [Fintype R] in
theorem per_bit (D : Lists V K) (h : ∀ a, Block (L a) 2)
    (hs : ∀ a, Invariant complement (L a)) (s : ℕ) [NeZero s] :
    codeEntropy (D.profile L) s = entropy fair -
      ((D.packet h).copies s).cost .information / (s * (D.d:ℝ)) := by
  have hb := D.binary h hs
  rw [← code_eq hb,hb.good.posterior_eq]
  have hid : (D.profile L).priorEntropy = entropy fair := by
    change (∑ _ : Fin D.d, entropy fair) / D.d = _
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel_left₀]
    exact_mod_cast NeZero.ne D.d
  rw [hid,Profile.information,← D.profile_eq h,div_mul_eq_div_div]
  exact congrArg (fun z => entropy fair - z / D.d) ((D.packet h).mutual_eq (by norm_num) s).symm

end Lists

def Growth (D : ℕ → Lists V K) (C : Counts V K) :=
  Tendsto (fun n => ((D n).d:ℝ)) atTop atTop ∧ C.Approaches (fun n => (D n).counts)

namespace Growth
include h hs
/-- One value for every positive number of repetitions of each list,
including a *single* unrepeated graph. -/
theorem common_limit (g : Growth D C) :
    ∃ c : ℝ, ∀ s : ℕ → ℕ, (∀ n, 0 < s n) →
      Tendsto (fun n => codeEntropy ((D n).profile L) (s n)) atTop (𝓝 c) := by
  obtain ⟨w,hw⟩ := (C.pop h).attained
  refine ⟨entropy fair - (C.pop h).value .information w,fun s hs' => ?_⟩
  let size := fun n => (s n:ℝ) * (D n).d
  let G := fun n => ((D n).packet h).copies (s n)
  have he (n) : 0 < size n :=
    mul_pos (Nat.cast_pos.mpr (hs' n)) (Nat.cast_pos.mpr (NeZero.pos _))
  have hl : Tendsto size atTop atTop :=
    tendsto_atTop_mono (fun n => le_mul_of_one_le_left (Nat.cast_nonneg _)
      (by exact_mod_cast hs' n)) g.1
  have hf : Profiles.Approaches G he atTop (C.pop h) := by
    refine ⟨stock_limit _ _ _ C.p.nn (w:=fun n => (D n).counts.p)
        (fun n => (D n).left_sum h (he n)) g.2.1,
      stock_limit _ _ _ C.nn (w:=fun n => (D n).counts.c)
        (fun n => (D n).right_sum h (he n)) g.2.2⟩
  apply (tendsto_const_nhds.sub (Population.limit hf hl hw.opt .information)).congr
  intro n
  let : NeZero (s n) := ⟨(hs' n).ne'⟩
  exact ((D n).per_bit h hs (s n)).symm

omit h hs in
theorem closed (g : Growth D C) (hL : ∀ a, Chan (L a) 2)
    {c : ℝ} {x : ℕ → Belief}
    (sym : ∀ n, SymmetricLaw (x n))
    (fp : ∀ n, (D n).counts.data.B L (x n) = x n)
    (best : ∀ n y, (D n).counts.data.bethe L y ≤ (D n).counts.data.bethe L (x n))
    (ht : Tendsto (fun n => (D n).counts.data.bethe L (x n)) atTop (𝓝 c)) :
    ∃ u, SymmetricLaw u ∧ C.data.B L u = u ∧
      (∀ y, C.data.bethe L y ≤ C.data.bethe L u) ∧ c = C.data.bethe L u := by
  obtain ⟨u,r,hr,hx⟩ := CompactSpace.tendsto_subseq x
  have hq := g.2.along hr.tendsto_atTop
  have hv := hq.bethe hL hx
  refine ⟨u,?_,?_,fun y => ?_,tendsto_nhds_unique (ht.comp hr.tendsto_atTop) hv⟩
  · intro f hf
    exact tendsto_nhds_unique_of_eventuallyEq (((av_ct (hf.comp (permute_ct _))).tendsto _).comp hx)
      (((av_ct hf).tendsto _).comp hx) (Eventually.of_forall fun i => sym (r i) f hf)
  · apply av_ext
    intro f hf
    exact tendsto_nhds_unique_of_eventuallyEq (hq.tests hL hx hf)
      (((av_ct hf).tendsto _).comp hx)
      (Eventually.of_forall fun i => congrArg (fun p => av p f) (fp (r i)))
  · exact le_of_tendsto_of_tendsto' (hq.bethe hL tendsto_const_nhds) hv fun i => best (r i) y


/-- The diagonal repeats can be chosen arbitrarily large, so the common
limit identifies the maximum without a continuity assumption on fixed sets. -/
theorem finite_bms (g : Growth D C) :
    ∃ u, SymmetricLaw u ∧ C.data.B L u = u ∧
      (∀ y, C.data.bethe L y ≤ C.data.bethe L u) ∧
      ∀ s : ℕ → ℕ, (∀ n, 0 < s n) →
        Tendsto (fun n => codeEntropy ((D n).profile L) (s n)) atTop (𝓝 (C.data.bethe L u)) := by
  obtain ⟨c,hc⟩ := common_limit h hs g
  choose x hy hf hb ht using fun n => code_formula ((D n).binary h hs)
  have he (n) : ∃ m : ℕ, 0 < m ∧
      dist (codeEntropy ((D n).profile L) m) (functional ((D n).profile L) (x n)) <
        1 / ((n:ℝ)+1) :=
    ((eventually_gt_atTop 0).and (Metric.tendsto_nhds.mp (ht n) _ (by positivity))).exists
  choose s hs' hs'' using he
  have hh : Tendsto (fun n => functional ((D n).profile L) (x n)) atTop (𝓝 c) := by
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun i => (dist_triangle _ (codeEntropy ((D i).profile L) (s i)) _).trans
        (add_le_add_left ((dist_comm _ _).trans_le (hs'' i).le) _)) ?_)
    simpa only [zero_add] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).add
      (tendsto_iff_dist_tendsto_zero.mp (hc s hs'))
  have hk (n) : (D n).counts.data.B L (x n) = x n :=
    ((D n).step L (x n) 0).symm.trans (congrFun (hf n) 0)
  simp_rw [Lists.charge] at hb hh
  obtain ⟨u,hu,hb',hv,he'⟩ := g.closed (fun i => (h i).toChan) hy hk hb hh
  exact ⟨u,hu,hb',hv,he' ▸ hc⟩
end Growth
end Codes.Density
