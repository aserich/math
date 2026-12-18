module
public import UE.NoMiss
public import UE.FibreModels

@[expose] public section
namespace UE.Repair
open Real Finset Filter Topology Function
open scoped Classical
noncomputable section
variable {V X : Type} {m k K D n : ℕ}

variable {L : ℕ → ℕ} {a : ℕ → ℝ} {y z ε δ : ℝ}

theorem iterate (hk : 3 ≤ k) (hy : UpperBranch k y)
    (j : ℕ) (ha : Tendsto a atTop (𝓝 0))
    (hm : Tendsto (fun n => (L n:ℝ)*a n) atTop (𝓝 (density k y))) (he : 0 < ε) :
    ∃ K : ℕ, ∀ᶠ n : ℕ in atTop, ∀ {V : Type} [Fintype V] [Nonempty V] (P : UE.Dist V),
      (∀ v, P v ≤ a n) → missing P (L n) k K ≤ survival y + (slope k y ^ j + ε) := by
  induction j generalizing a ε with
  | zero =>
    refine ⟨0,Eventually.of_forall ?_⟩
    intro n V _ _ P _
    rw [pow_zero]
    have hu : missing P (L n) k 0 ≤ 1 :=
      ((iid (iid P k) (L n)).mono (fun x => chance_le P (fun v => ¬ Free x 0 v))).trans_eq
        (Dist.const _ _)
    linarith [(surv hy.pos).1]
  | succ j ih =>
    let c := density k y
    have hc : 0 < c := density_pos (by omega) hy.pos
    have ht : Tendsto (fun n => 1-a n) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1:ℝ))).sub ha
    have hl := hm.div ht one_ne_zero
    simp only [div_one] at hl
    have hb := ha.div ht one_ne_zero
    simp only [div_one] at hb
    obtain ⟨K,hK⟩ := ih hb (by simpa only [Pi.div_def, mul_div_assoc] using hl) (half_pos he)
    have hD : Tendsto (fun n : ℕ => c*k/(n:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop size_top
    obtain ⟨D,hD,h0⟩ := ((hD.eventually (gt_mem_nhds (half_pos he))).and
      (eventually_gt_atTop 0)).exists
    have htoll : Tendsto (fun n => toll k K D c (a n) (L n*a n)) atTop (𝓝 (c*k/D)) := by
      have hh : ContinuousAt (fun x : ℝ × ℝ => toll k K D c x.1 x.2) (0,c) := by
        unfold toll
        fun_prop (disch := positivity)
      have hd := hh.tendsto.comp (ha.prodMk_nhds hm)
      simpa [toll,c,Function.comp_def] using hd
    refine ⟨D*K+1,?_⟩
    filter_upwards [hK,ha.eventually (gt_mem_nhds zero_lt_one),
      htoll.eventually (gt_mem_nhds hD)] with n hn ha' ht'
    intro V _ _ P hp
    have hnn := (P.nn (Classical.arbitrary V)).trans (hp _)
    refine (step hk hy hnn ha' hp h0 (hn (V := V))).trans ?_
    have hs : slope k y < 1 := (support_slope hk hy).2
    rw [pow_succ']
    change toll _ _ _ (density k y) _ _ < _ at ht'
    nlinarith only [ht',mul_le_of_le_one_left (half_pos he).le hs.le]

theorem covered (hk : 3 ≤ k) (hy : UpperBranch k y)
    (hm : HasRate L (density k y)) : Fibre.Coverage k L (survival y) := by
  intro δ hd
  have hs : slope k y ∈ Set.Ico (0:ℝ) 1 := support_slope hk hy
  obtain ⟨j,hj⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hs.1 hs.2).eventually
    (gt_mem_nhds (half_pos hd))).exists
  have ha : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop size_top
  obtain ⟨K,hK⟩ := iterate (L := L) hk hy j ha
    (by simpa only [← mul_div_assoc,mul_one] using (show Tendsto _ _ _ from hm)) (half_pos hd)
  refine ⟨K,?_⟩
  filter_upwards [hK] with n hn
  intro V _ _ _ hv
  have hp := hn (uniformLaw V) (by intro v; simp [uniformLaw,Dist.uniform,hv,one_div])
  have he (x : Table V (L n) k) : blocked (uniformLaw V) x K =
      1-((univ.filter (Free x K)).card:ℝ)/n := by
    have hv' := mass_unif (univ.filter (Free x K))
    rw [hv] at hv'
    rw [blocked,chance_not,← hv']
    congr 1
    apply Dist.eq
    intro i
    simp [token,mask_def]
  unfold missing at hp
  simp_rw [he] at hp
  change slope k y ^ j < δ/2 at hj
  exact hp.trans (by linarith)

variable {A M : Type} [Fintype M] [Fintype A] [Nonempty A] [DecidableEq A]

/-- Joint convergence for the canonical set, every competing set and the
    two-site agreement, for each of the sampling conventions. -/
theorem canonical_limit (W : Rules A M k) (hk : 3 ≤ k)
    (hz : 0 < z) (he : truncMean z = k) (hy : z < y)
    (hm : HasRate L (density k y)) (hc : ∃ a, W.common a) (hq : 2 ≤ Fintype.card A)
    (heps : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V],
      Fintype.card V = n →
      (∀ mode, chance (law W mode V (L n)) (fun X => ¬Fibre.Result W (survival y) ε X) ≤ δ) ∧
      Fibre.Simple W V (L n) (survival y) ε δ :=
  Fibre.all_models W hk hz he hy hm hc hq
    (covered hk ((show UpperBranch k z from ⟨hz,he.ge⟩).mono hy.le) hm) heps hd

end
end UE.Repair
