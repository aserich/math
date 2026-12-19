module
public import ModuleSAT.Schedule

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Finite G] [Finite F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}
  {M N D R : ℕ → ℕ} {u' v' : ℕ → ℝ}
  {f g : Law G → ℝ}

theorem span_pin_test (w : Marks G F k) (M : ℕ → ℕ) (hf : Tame f a) :
    Vanishes (fun n => view w (n+1) (M n) (spanAt (n+1)) f -
      view w (n+1) (M n) (spanAt n) f) := by
  have hh : Vanishes (fun n => 2*a / ((spanAt n:ℝ)+2)) := by
    exact tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (f := fun n => (spanAt n:ℝ)) (fun _ => le_add_of_nonneg_right (by norm_num))
      (tendsto_natCast_atTop_atTop.comp span_thin.grows))
  apply hh.bound
  refine Eventually.of_forall fun n => ?_
  rcases span_step n with hn|hn
  · rw [hn,sub_self,abs_zero]
    have he := hf.nn
    positivity
  rw [hn]
  exact pin_change _ _ _ hf

theorem jump_test (w : Marks G F k) (ht : 0 ≤ t) (hf : Tame f a) :
    Vanishes (fun n => view w (n+1) (countAt t (n+1)) (spanAt n) f -
      view w (n+1) (countAt t n) (spanAt n) f) := by
  apply (((budget_vanish G k span_thin.grows).left (a*scaleTV)).left (⌈t+2⌉₊:ℝ)).bound
  refine Eventually.of_forall fun n => ?_
  rw [count_next ht]
  exact (row_tests _ _ _ _ hf).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (jump_bound ht n))
    (mul_nonneg (mul_nonneg hf.nn scaleTV_pos.le) (budget_nn _ _ _)))

theorem jump_volume (w : Marks G F k) (ht : 0 ≤ t) :
    Vanishes (fun n => volume w (n+1) (countAt t n) (spanAt n) -
      volume w (n+1) (countAt t (n+1)) (spanAt n) -
      jump t n * view w (n+1) (countAt t n) (spanAt n) (gain w)) := by
  let l := ⌈t+2⌉₊
  let B := log (Nat.card F) + l * (log (Nat.card F)*(k+1:ℝ) * scaleTV)
  have he : 0 ≤ B := add_nonneg (group_nn F) (mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (gain_tame w).nn scaleTV_pos.le))
  apply (((budget_vanish G k span_thin.grows).left B).left (l:ℝ)).bound
  refine Eventually.of_forall fun n => ?_
  rw [count_next ht]
  exact (many_delta _ _ _ _ (jump_bound ht n)).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (jump_bound ht n)) (mul_nonneg he (budget_nn _ _ _)))

def sampleGain (w : Marks G F k) (t : ℝ) (n : ℕ) :=
  view w n (countAt t n) (spanAt n) (gain w)

theorem sampleGain_change (w : Marks G F k) (ht : 0 ≤ t) :
    Vanishes (fun n => sampleGain w t (n+1) - sampleGain w t n) := by
  have he := view_change w (count_density ht) span_thin (gain_tame w)
  have hh := span_pin_test w (fun n => countAt t (n+1)) (gain_tame w)
  refine ((hh.add (jump_test w ht (gain_tame w))).add he).congr ?_
  exact Eventually.of_forall fun n => by unfold sampleGain;ring

def frac (t : ℝ) (n : ℕ) := (countAt t n:ℝ) - t * n

def adjusted (w : Marks G F k) (t : ℝ) (n : ℕ) :=
  volume w n (countAt t n) (spanAt n) + frac t n * sampleGain w t n

theorem frac_change (ht : 0 ≤ t) (n : ℕ) :
    frac t (n+1) = frac t n + jump t n - t := by
  rw [frac,frac,count_next ht,Nat.cast_succ,Nat.cast_add]
  ring

theorem adjusted_increment (w : Marks G F k) (ht : 0 ≤ t) (ha : best w t 0 < a) :
    ∀ᶠ n in atTop, adjusted w t (n+1) - adjusted w t n < a := by
  have he := volume_change w (count_density ht) span_thin
  have hv := jump_volume w ht
  have hu := (view_change w (count_density ht) span_thin (gain_tame w)).bdd
    (v' := fun n => (jump t n:ℝ)) (b := (⌈t+2⌉₊:ℝ))
    (Eventually.of_forall fun n => by rw [abs_of_nonneg (by positivity)];exact_mod_cast jump_bound ht n)
  have hw := (sampleGain_change w ht).bdd (v' := fun n => frac t (n+1))
    (Eventually.of_forall fun n => count_round ht (n+1))
  have hz := (((he.sub hv).sub hu).add hw)
  unfold Vanishes at hz
  obtain ⟨b,hb,hb'⟩ := exists_between ha
  filter_upwards [score_ceiling w (count_density ht) span_thin hb,
    hz.eventually_lt_const (sub_pos.mpr hb')] with n hn hm
  have hd : volume w (n+1) (countAt t (n+1)) (spanAt (n+1)) ≤
      volume w (n+1) (countAt t (n+1)) (spanAt n) := by
    rcases span_step n with hh|hh
    · exact le_of_eq (by rw [hh])
    rw [hh];exact more_pins _ _ _
  rw [frac_change ht] at hm
  unfold adjusted
  rw [frac_change ht]
  unfold sampleGain at hm ⊢
  linarith

end
end ModuleSAT

