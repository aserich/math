module
public import OddSpin.CutPattern

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal
namespace OddSpin.Tree
noncomputable section
open Replica

/-! # One-cut prediction rule

The extension probability is independent of the old heights after
the cut pattern is fixed. This is the projectivity needed for the
empirical-law proof of the projection lemma. -/

variable {T U : Shape} {n : ℕ} {b : Names} {m : ℝ}

def factor (n : ℕ) (m : ℝ) (b : Names) :=
  if b n ∈ groups n b then number n b (b n) - m else (groups n b).card * m

lemma factor_pos (hn : 0 < n) (hm : m ∈ Ioo (0:ℝ) 1) (b : Names) : 0 < factor n m b := by
  unfold factor
  split
  · next h => exact sub_pos.mpr (hm.2.trans_le (pos_number h))
  · have h : 0 < (groups n b).card := Finset.card_pos.mpr ⟨_,mem_groups hn b⟩
    exact mul_pos (Nat.cast_pos.mpr h) hm.1

lemma fresh_hits (hT : Valid n T) (hm : m ∈ Ioo (0:ℝ) 1)
    (hp : Pattern n m b T) :
    fresh n T (hits n m b) = n - (groups n b).card * m := by
  let f := fun (v : ℕ) (U : Shape) => yes (m ≤ U n (rep n b v))
  have hf : ∀ v, Measurable (f v) :=
    fun _ => yes_meas (measurableSet_le measurable_const (by fun_prop))
  have he (v : ℕ) (hv : v ∈ groups n b) : fresh n T (f v) = number n b v - m := by
    obtain ⟨hi,hh⟩ := rep_ok hv
    rw [show f v = (fun U => yes (m ≤ U n (rep n b v))) from rfl, fresh_ball hT hi
      ⟨hm.1.le,hm.2.le⟩,pat_mass hp hi,hh]
  unfold hits
  rw [fresh_sum n T _ f hf (fun _ _ => yes_bd _),Finset.sum_congr rfl he,
    Finset.sum_sub_distrib,number_sum,Finset.sum_const,nsmul_eq_mul]

lemma hits_meas (n : ℕ) (m : ℝ) (b : Names) : Measurable (hits n m b) :=
  Finset.measurable_fun_sum _ fun _ _ =>
    yes_meas (measurableSet_le measurable_const (by fun_prop))

lemma hits_bd (n : ℕ) (m : ℝ) (b : Names) (U : Shape) :
    |hits n m b U| ≤ (groups n b).card := by
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (fun _ _ => yes_bd _)).trans_eq (by simp))

lemma pattern_rate (hT : Valid n T) (hm : m ∈ Ioo (0:ℝ) 1)
    (hp : Pattern n m b T) :
    fresh n T (fun V => yes (Pattern (n+1) m b V)) = factor n m b := by
  rw [factor]
  split
  · next hv =>
      obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hv
      have hl := Finset.mem_range.mp hi
      have h₁ : fresh n T (fun V => yes (Pattern (n+1) m b V)) =
          fresh n T (fun V => yes (m ≤ V n i)) :=
        fresh_congr fun j _ _ hu => congrArg yes (propext (pattern_join (hT.add_valid j hu)
          (add_agrees le_rfl) hm.2.le hp hl he.symm))
      rw [h₁,fresh_ball hT hl ⟨hm.1.le,hm.2.le⟩,pat_mass hp hl,he]
  · next hv =>
      have he : fresh n T (fun V => yes (Pattern (n+1) m b V) + hits n m b V) =
          fresh n T (fun _ => 1) :=
        fresh_congr fun j _ _ hu => pattern_new (hT.add_valid j hu) (add_agrees le_rfl)
          hm.2.le hp hv
      rw [fresh_add (f:=fun V => yes (Pattern (n+1) m b V)) _ _
        (yes_meas (pat_meas _ _ _)) (hits_meas _ _ _) (fun _ => yes_bd _)
        (hits_bd _ _ _),fresh_hits hT hm hp,fresh_const] at he
      linarith

def slice (n : ℕ) (m : ℝ) (b : Names) : Measure Shape :=
  (law n).restrict {T | Pattern n m b T}

instance (n : ℕ) (m : ℝ) (b : Names) : IsFiniteMeasure (slice n m b) :=
  inferInstanceAs (IsFiniteMeasure ((law n).restrict _))

lemma indicator_yes {X : Type*} (p : X → Prop) (f : X → ℝ) :
    {x | p x}.indicator f = fun x => f x * yes (p x) := by
  ext x
  by_cases h : p x
  · rw [indicator_of_mem (show x ∈ {x | p x} from h),yes_of h,mul_one]
  rw [indicator_of_notMem (show x ∉ {x | p x} from h),no_of h,mul_zero]

lemma slice_integral {f : Shape → ℝ} (n : ℕ) (m : ℝ) (b : Names) :
    ∫ T, f T ∂slice n m b = ∫ T, f T * yes (Pattern n m b T) ∂law n := by
  rw [slice,← integral_indicator (pat_meas _ _ _),indicator_yes]

lemma slice_step {f : Shape → ℝ} {B : ℝ} (hn : 0 < n)
    (hm : m ∈ Ioo (0:ℝ) 1) (b : Names) (hf : Measurable f) (hb : ∀ V, |f V| ≤ B) :
    ∫ V, f (pick n id V) ∂slice (n+1) m b =
      factor n m b / n * ∫ V, f V ∂slice n m b := by
  let g := fun V => f (pick n id V) * yes (Pattern (n+1) m b V)
  have hg : Measurable g :=
    (hf.comp (pick_meas _ _)).mul (yes_meas (pat_meas _ _ _))
  have hbg (V : Shape) : |g V| ≤ B*1 :=
    (abs_mul _ _).trans_le (mul_le_mul (hb _) (yes_bd _) (abs_nonneg _)
      ((abs_nonneg _).trans (hb V)))
  have he : (fun T => fresh n T g) =ᵐ[law n] fun T =>
      factor n m b * (f T * yes (Pattern n m b T)) := by
    filter_upwards [valid_ae n] with T hT
    have h₁ (i : ℕ) (u : ℝ) : pick n id (add T n i u) = T := by
      apply Eq.trans _ hT.pick_id
      funext j k
      by_cases h : j < n ∧ k < n
      · rw [pick_at h.1 h.2,pick_at h.1 h.2]
        exact add_old h.1.ne h.2.ne
      simp [pick,h]
    have he' : fresh n T g = f T * fresh n T (fun V => yes (Pattern (n+1) m b V)) := by
      rw [← fresh_scale]
      exact fresh_congr fun i _ u _ => by simp only [g,h₁ i u]
    rw [he']
    by_cases hp : Pattern n m b T
    · rw [pattern_rate hT hm hp,yes_of hp,mul_one,mul_comm]
    have hz : fresh n T (fun V => yes (Pattern (n+1) m b V)) = fresh n T (fun _ => 0) :=
      fresh_congr fun i _ u hu => no_of fun hh =>
        hp (((pattern_extend (hT.add_valid i hu) (add_agrees le_rfl) hm.2.le).mp hh).1)
    rw [no_of hp,hz,fresh_const]; ring
  rw [slice_integral,slice_integral,grow_integral hn hg hbg,integral_congr_ae he,integral_const_mul]
  ring

end
end OddSpin.Tree
