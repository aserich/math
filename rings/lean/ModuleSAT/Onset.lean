module
public import ModuleSAT.UpperSide

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Fintype G] [Fintype F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}
  {M N D R : ℕ → ℕ} {u' v' : ℕ → ℝ}
  {f g : Law G → ℝ}
  {H J : AddSubgroup F}
  {p : Dist (G →+ F)} {K : AddSubgroup G} {α β : G →+ F}
  {Y : G → AddSubgroup F}
  {q : Dist F} {Z : Batch G F k n m}

theorem best_continuous {G F : Type} [AddCommGroup G] [AddCommGroup F] [Finite G] [Finite F] (w : Marks G F k) :
    Continuous (fun t : ℝ => best w (max t 0) 0) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hh : Continuous (fun s : ℝ => max s 0) := continuous_id.max continuous_const
  have hd := (((hh.tendsto t).sub_const (max t 0)).abs).mul_const (log (Nat.card F))
  rw [sub_self,abs_zero,zero_mul] at hd
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_) hd
  rw [Real.norm_eq_abs,abs_le]
  have he := best_close w (x := 0) le_rfl (le_max_right s 0) (le_max_right t 0)
  rw [abs_sub_comm] at he
  constructor <;> linarith [best_close w (x := 0) le_rfl (le_max_right t 0) (le_max_right s 0)]

def feasibleRates (p : Dist (G →+ F)) (q : Dist F) (k : ℕ) :=
  {t | 0 ≤ t ∧ ∃ z, pressure (iid p k) (targets p q k z) t = 0}

def critical (p : Dist (G →+ F)) (q : Dist F) (k : ℕ) := sSup (feasibleRates p q k)

theorem rates_closed (p : Dist (G →+ F)) (q : Dist F) (k : ℕ) :
    IsClosed (feasibleRates p q k) := by
  let w := iid p k
  have he : feasibleRates p q k =
      {t | 0 ≤ t ∧ ∃ z, pressure w (targets p q k z) (max t 0) = 0} := by
    ext t
    by_cases h : 0 ≤ t <;> simp [feasibleRates,w,h]
  rw [he,Set.ofPred_and,Set.ofPred_exists]
  refine isClosed_Ici.inter (isClosed_iUnion_of_finite fun z => isClosed_eq ?_ continuous_const)
  exact ((((continuous_id.max continuous_const).mul continuous_const).add
    (best_continuous w)).sub (best_continuous (quotientLaw w (targets p q k z))))

theorem rate_bound (hc : ∀ z, targets p q k z ≠ ⊥) {t : ℝ} (h : t ∈ feasibleRates p q k) :
    t ≤ log (Nat.card G) / log 2 := by
  obtain ⟨ht,z,hz⟩ := h
  have hg := hsize_gap (bot_lt_iff_ne_bot.mpr (hc z))
  rw [hsize_bot,sub_zero] at hg
  rw [le_div_iff₀ log2_pos]
  exact (mul_le_mul_of_nonneg_left hg ht).trans (sub_nonpos.mp
    ((pressure_bound _ _ ht).trans_eq hz))

theorem rates_bounded (hc : ∀ z, targets p q k z ≠ ⊥) : BddAbove (feasibleRates p q k) :=
  ⟨_,fun _ h => rate_bound hc h⟩

theorem critical_mem (hc : ∀ z, targets p q k z ≠ ⊥) :
    critical p q k ∈ feasibleRates p q k :=
  (rates_closed _ _ _).csSup_mem ⟨0,le_rfl,0,pressure_zero _ _⟩ (rates_bounded hc)

theorem no_rate (hc : ∀ z, targets p q k z ≠ ⊥) (h : critical p q k < t) (z : G) :
    0 < pressure (iid p k) (targets p q k z) t := by
  have ht := (critical_mem hc).1.trans h.le
  exact (pressure_nn _ _ ht).lt_of_ne fun he =>
    h.not_ge (le_csSup (rates_bounded hc) ⟨ht,z,he.symm⟩)

theorem onset_failure (hc : ∀ z, targets p q k z ≠ ⊥)
    (hk : 3 ≤ k) (h : Density M t) (ht : critical p q k < t) :
    Vanishes (fun n => success (iid p k) q (n+1) (M n)) := by
  obtain ⟨s,hs,hs'⟩ := exists_between ht
  have hp := (critical_mem hc).1.trans_lt hs
  exact unsolvable p q hk (count_density hp.le) h hp hs' (no_rate hc hs)

end
end ModuleSAT

