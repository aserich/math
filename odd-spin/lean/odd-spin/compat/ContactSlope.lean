-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import ContactCounts

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false


lemma log_slope {x y : ℝ} (hx : 1/2 ≤ x) (hy : 1/2 ≤ y) :
    |Real.log x - Real.log y| ≤ 2*|x-y| := by
  have aux {a b : ℝ} (ha : 1/2 ≤ a) (hb : 1/2 ≤ b) :
      Real.log a - Real.log b ≤ 2*|a-b| := by
    have ha' : 0 < a := by linarith
    have hb' : 0 < b := by linarith
    rw [← Real.log_div ha'.ne' hb'.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos ha' hb')).trans ?_
    rw [sub_le_iff_le_add,div_le_iff₀ hb']
    nlinarith [le_abs_self (a-b),abs_nonneg (a-b)]
  apply abs_le.mpr
  refine ⟨?_,aux hx hy⟩
  have h := aux hy hx
  rw [abs_sub_comm y x] at h
  linarith

lemma affine_slope {d e t u v : ℝ} (hd : |d| ≤ 1) (he : |e| ≤ 1)
    (ht : |t| ≤ 1/4) (hu : |u| ≤ 1/4) (hv : |v| ≤ 1/4) :
    |Real.log (1+t*d+u*e) - Real.log (1+t*d+v*e)| ≤ 2*|v-u| := by
  have lo (w : ℝ) (hw : |w| ≤ 1/4) : 1/2 ≤ 1+t*d+w*e := by
    have h1 : |t*d| ≤ 1/4 := by rw [abs_mul]; nlinarith [abs_nonneg t]
    have h2 : |w*e| ≤ 1/4 := by rw [abs_mul]; nlinarith [abs_nonneg w]
    linarith [(abs_le.mp h1).1,(abs_le.mp h2).1]
  refine (log_slope (lo u hu) (lo v hv)).trans ?_
  rw [add_sub_add_left_eq_sub,← sub_mul,abs_mul,abs_sub_comm u v]
  gcongr
  exact mul_le_of_le_one_right (abs_nonneg _) he


lemma in_box {n : ℕ} {u : ℝ} (h : u ∈ Icc (probeLow n) (probeHigh n)) : |u| ≤ 1/4 :=
  (abs_of_pos ((probeLow_pos n).trans_le h.1)).le.trans (h.2.trans (probeHigh_lt_quarter n).le)

section
variable {Ω I : Type} [Fintype Ω] {A : I → Type} [∀ i, Fintype (A i)] {L : ℕ}

theorem root_slope (T : KernelTower Ω L) (Q : (i : I) → Fin L → FiniteLaw (A i))
    (m : Fin L → ℝ) (hm : ∀ i, 0 < m i) (b : FinitePath Ω L → ℝ) {n : ℕ}
    (xs : Fin n → I) (sel : I → Bool)
    (fixed D E : (i : I) → FinitePath Ω L → FinitePath (A i) L → ℝ)
    (hD : ∀ i x y, |D i x y| ≤ 1) (hE : ∀ i x y, |E i x y| ≤ 1)
    {t u v : ℝ} (ht : |t| ≤ 1/4) (hu : |u| ≤ 1/4) (hv : |v| ≤ 1/4) :
    |root T Q m b xs (selectedFactor sel fixed D E t u) -
      root T Q m b xs (selectedFactor sel fixed D E t v)| ≤
        (∑ i, if sel (xs i) then (1:ℝ) else 0) * (2*|v-u|) := by
  apply backwardLog_stability L _ m hm
  intro y
  simp only [HeterogeneousMarks.logWeight,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib,
    Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
  unfold selectedFactor
  split_ifs
  · rw [one_mul]
    exact affine_slope (hD _ _ _) (hE _ _ _) ht hu hv
  · simp
end

theorem X_slope (M : Family) (L N : ℕ) (u : Kind L → ℝ) (j : Kind L)
    {v : ℝ} (hu : u j ∈ Icc (probeLow j.2) (probeHigh j.2))
    (hv : v ∈ Icc (probeLow j.2) (probeHigh j.2)) (z : Roots L N) :
    |X M L N u j (u j) z - X M L N u j v z| ≤ selectedCount j z * (2*|v-u j|) := by
  let ys := rootArray z.2.2.1 z.2.2.2
  have hh := root_slope (M.tower L N) (fun i : Labels L (Site N) => prior i.1.1)
    (gridExponents L) (gridExponents_pos L) (base M L N z.1 z.2.1.1 z.2.1.2) ys
    (fun i => decide (i.1 = j)) (dictionaryFactor (probe M direction N) (probe M anchor N) u)
    (fun i => probe M direction N i.1.1 i.2) (fun i => probe M anchor N i.1.1 i.2)
    (fun _ _ _ => direction_bound _ _ _) (fun _ _ _ => anchor_bound _ _ _)
    (extractionProbe_abs_le_quarter j.2) (in_box hu) (in_box hv)
  simpa only [X,logAt,ys,selectedCount,counter,indicator,decide_eq_true_eq] using hh

theorem pressure_slope (M : Family) (L N : ℕ) (u : Kind L → ℝ) (j : Kind L)
    {v : ℝ} (hu : u j ∈ Icc (probeLow j.2) (probeHigh j.2))
    (hv : v ∈ Icc (probeLow j.2) (probeHigh j.2))
    (hi : Integrable (X M L N u j (u j)) (P M L N))
    (hi' : Integrable (X M L N u j v) (P M L N)) :
    (∫ z, X M L N u j (u j) z ∂P M L N) - (∫ z, X M L N u j v z ∂P M L N) ≤
      2*((weights L).real {j}*scoreScale N)*|v-u j| := by
  obtain ⟨hc,hm⟩ := selectedCount_mean M L N j
  rw [← integral_sub hi hi']
  refine (integral_mono (hi.sub hi') (hc.mul_const (2*|v-u j|))
    (fun z => (le_abs_self _).trans (X_slope M L N u j hu hv z))).trans ?_
  rw [integral_mul_const,hm]
  exact le_of_eq (by ring)

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
