module
public import OddSpin.ObservedTape

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Full support and projective consistency of retained trees
The conditional extension probability is constant on every old tape.
Indeed the birth rule uses only comparisons at the retained cuts. -/
open Set
variable {n l : ℕ} {ms : List ℝ} {T U : Shape} {σ : ℕ → ℕ} {f : Shape → ℝ} {C : ℝ}

def jumpMass (n : ℕ) (ms : List ℝ) (T : Shape) :=
  fresh n (pick n id T) (reading (n+1) ms T) / n

lemma reading_nn (n : ℕ) (ms : List ℝ) (T U : Shape) : 0 ≤ reading n ms T U := by
  unfold reading yes
  split <;> norm_num

lemma jumpMass_pos (ht : Good (n+1) T) (hn : 0<n) (ms : List ℝ) :
    0 < jumpMass n ms T := by
  obtain ⟨i,hi,b,hb,h⟩ := ht.extensions hn ms
  let f := reading (n+1) ms T
  let g := fun t => f (add (pick n id T) n i t)
  have hg : Measurable g :=
    (reading_reads _ _ _).meas.comp ((add_meas n i).comp
      (measurable_const.prodMk measurable_id'))
  have hh : ∫ t, yes (t ∈ Ioc (T n i) b) ∂Replica.unit = b-T n i := by
    rw [yes_integral (p:=fun t => t ∈ Ioc (T n i) b) _ measurableSet_Ioc]
    change Replica.unit.real (Ioc (T n i) b) = _
    rw [Replica.unit,measureReal_restrict_apply measurableSet_Ioc,
      inter_eq_self_of_subset_left (Ioc_subset_Ioc (ht.nn _ _) hb.2),
      Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr hb.1.le)]
  refine div_pos ?_ (Nat.cast_pos.mpr hn)
  refine lt_of_lt_of_le (b:=∫ t, g t ∂Replica.unit) ?_
    (Finset.single_le_sum (f:=fun i => ∫ t, f (add (pick n id T) n i t) ∂Replica.unit)
      (fun _ _ => integral_nonneg (fun _ => reading_nn ..)) (Finset.mem_range.mpr hi))
  refine lt_of_lt_of_le ((sub_pos.mpr hb.1).trans_eq hh.symm)
    (integral_mono (Replica.bounded (yes_meas measurableSet_Ioc) (fun _ => yes_bd _))
      (Replica.bounded hg (fun _ => yes_bd _)) ?_)
  intro t
  by_cases hu : t ∈ Ioc (T n i) b
  · exact (yes_of hu).trans_le (yes_of (h t hu)).ge
  exact (no_of hu).trans_le (reading_nn ..)

lemma portion_step (hn : 0<n) (ms : List ℝ) (T : Shape)
    (hf : Measurable f) (hb : ∀ V, |f V| ≤ C) :
    ∫ V, f (pick n id V) ∂portion (n+1) ms T =
      jumpMass n ms T * ∫ V, f V ∂portion n ms (pick n id T) := by
  let g := fun V => f (pick n id V) * reading (n+1) ms T V
  have hg : Measurable g :=
    (hf.comp (pick_meas _ _)).mul (reading_reads _ _ _).meas
  have hbg (V : Shape) : |g V| ≤ C*1 :=
    (abs_mul _ _).trans_le (mul_le_mul (hb _) (yes_bd _) (abs_nonneg _)
      ((abs_nonneg _).trans (hb V)))
  have he : (fun U => fresh n U g) =ᵐ[Tree.law n] fun U =>
      fresh n (pick n id T) (reading (n+1) ms T) * (f U * reading n ms (pick n id T) U) := by
    filter_upwards [valid_ae n] with U hU
    have h₁ (i : ℕ) (u : ℝ) : pick n id (add U n i u) = U := by
      apply Eq.trans _ hU.pick_id
      funext j k
      by_cases h : j < n ∧ k < n
      · rw [pick_at h.1 h.2,pick_at h.1 h.2]
        exact add_old h.1.ne h.2.ne
      simp [pick,h]
    have he' : fresh n U g = f U * fresh n U (reading (n+1) ms T) := by
      rw [← fresh_scale]
      exact fresh_congr fun i _ u _ => by simp only [g,h₁ i u]
    rw [he',show reading n ms (pick n id T) U = yes (EqualAt n ms U (pick n id T)) from rfl]
    by_cases hp : EqualAt n ms U (pick n id T)
    · have h := (reading_reads _ _ T).fresh _ _ hp
      dsimp only at h
      rw [h,yes_of hp,mul_one,mul_comm]
    have hz : fresh n U (reading (n+1) ms T) = fresh n U (fun _ => 0) := by
      apply fresh_congr
      intro i _ u _
      refine no_of fun hh => hp (fun r hr j hj k hk => ?_)
      have h := hh r hr j (by omega) k (by omega)
      rw [add_old hj.ne hk.ne] at h
      rw [pick_at hj hk]
      exact h
    rw [no_of hp,hz,fresh_const]; ring
  rw [portion_integral,portion_integral,grow_integral hn hg hbg,integral_congr_ae he,
    integral_const_mul,jumpMass]
  ring

lemma chance_step (hn : 0<n) (ms : List ℝ) (T : Shape) :
    chance (n+1) ms T = jumpMass n ms T * chance n ms (pick n id T) :=
  portion_step hn ms T (f:=fun _ => 1) measurable_const (fun _ => le_rfl)

theorem chance_pos (ht : Good n T) (ms : List ℝ) : 0 < chance n ms T := by
  induction n generalizing T with
  | zero =>
    rw [chance_eq,show event 0 ms T = univ by ext; simp [event,EqualAt]]; simp
  | succ n ih =>
    by_cases hn : n=0
    · subst n
      have he : (fun U => reading 1 ms T U) =ᵐ[Tree.law 1] fun _ => (1:ℝ) := by
        filter_upwards [valid_ae 1] with U hu
        apply yes_of
        intro a ha i hi j hj
        have h : i=j := by omega
        subst j; rw [hu.refl hi,ht.refl hi]
      rw [chance,portion_integral]
      simp only [one_mul]
      rw [integral_congr_ae he]; simp
    rw [chance_step (Nat.pos_of_ne_zero hn)]
    exact mul_pos (jumpMass_pos ht (Nat.pos_of_ne_zero hn) ms) (ih (ht.trim n.le_succ))



lemma Good.find_tape (ht : Good n T) (ms : List ℝ) {p : Shape → Prop}
    (h : ∀ᵐ U ∂Tree.law n, p U) :
    ∃ U, EqualAt n ms U T ∧ p U := by
  by_contra! h'
  have he : chance n ms T = 0 := by
    apply integral_eq_zero_of_ae
    have hu : ∀ᵐ U ∂portion n ms T, p U := ae_restrict_of_ae h
    filter_upwards [portion_ae n ms T,hu] with U hv hw
    exact False.elim (h' U hv.2 hw)
  exact (chance_pos ht ms).ne' he

end
end OddSpin.Layer
