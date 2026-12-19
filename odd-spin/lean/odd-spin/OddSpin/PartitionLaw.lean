module
public import OddSpin.PatternGrowth

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal
namespace OddSpin.Tree
noncomputable section
open Replica

/-! # Projectivity after conditioning on names at one height -/

variable {n l : ℕ} {σ : ℕ → ℕ} {b b' : Names} {m C : ℝ} {f : Shape → ℝ}

def mass (n : ℕ) (m : ℝ) (b : Names) := ∫ _ : Shape, (1:ℝ) ∂slice n m b

lemma mass_eq (n : ℕ) (m : ℝ) (b : Names) :
    mass n m b = (law n).real {T | Pattern n m b T} := by
  simp [mass,slice]

lemma mass_step (hn : 0 < n) (hm : m ∈ Ioo (0:ℝ) 1) (b : Names) :
    mass (n+1) m b = factor n m b / n * mass n m b :=
  slice_step (f:=fun _ => 1) hn hm b measurable_const (fun _ => le_rfl)

lemma mass_pos (hn : 0 < n) (hm : m ∈ Ioo (0:ℝ) 1) (b : Names) :
    0 < mass n m b := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n=0
    · subst n
      have he : (fun T => yes (Pattern 1 m b T)) =ᵐ[law 1] (fun _ => (1:ℝ)) := by
        filter_upwards [valid_ae 1] with T ht
        apply yes_of
        intro i hi j hj
        have hi' : i=0 := by omega
        have hj' : j=0 := by omega
        subst i; subst j
        exact iff_of_true (hm.2.le.trans_eq (ht.refl (by omega)).symm) rfl
      rw [mass_eq,← yes_integral (law 1) (pat_meas _ _ _),integral_congr_ae he]
      simp
    have hp := Nat.pos_of_ne_zero h
    rw [mass_step hp hm]
    exact mul_pos (div_pos (factor_pos hp hm b) (Nat.cast_pos.mpr hp)) (ih hp)

def given (n : ℕ) (m : ℝ) (b : Names) (f : Shape → ℝ) :=
  (∫ T, f T ∂slice n m b) / mass n m b

lemma slice_ae (n : ℕ) (m : ℝ) (b : Names) :
    ∀ᵐ T ∂slice n m b, Valid n T ∧ Pattern n m b T :=
  (ae_restrict_of_ae (valid_ae n)).and (ae_restrict_mem (pat_meas n m b))

lemma given_congr {g : Shape → ℝ} (h : ∀ T, Valid n T → Pattern n m b T → f T = g T) :
    given n m b f = given n m b g := by
  unfold given
  congr 1
  apply integral_congr_ae
  filter_upwards [slice_ae n m b] with T ht using h T ht.1 ht.2

lemma given_step (hn : 0 < n) (hm : m ∈ Ioo (0:ℝ) 1) (b : Names)
    (hf : Measurable f) (hb : ∀ V, |f V| ≤ C) :
    given (n+1) m b (fun V => f (pick n id V)) = given n m b f := by
  rw [given,given,slice_step hn hm b hf hb,mass_step hn hm,
    mul_div_mul_left _ _ (div_pos (factor_pos hn hm b) (Nat.cast_pos.mpr hn)).ne']

lemma given_prefix (hn : 0 < n) (hl : n ≤ l) (hm : m ∈ Ioo (0:ℝ) 1) (b : Names)
    (hf : Measurable f) (hb : ∀ V, |f V| ≤ C) :
    given l m b (fun V => f (pick n id V)) = given n m b f := by
  induction hl with
  | refl =>
    apply given_congr
    intro T ht _
    rw [ht.pick_id]
  | @step l h ih =>
    rw [← ih,← given_step (f:=fun V => f (pick n id V)) (hn.trans_le h) hm b
      (hf.comp (pick_meas _ _)) (fun _ => hb _)]
    apply given_congr
    intro T _ _
    exact congrArg f (pick_comp (l:=l) (σ:=id) (γ:=id) (n:=n) (fun _ hi => hi.trans_le h) T).symm

lemma given_law (h : Correct n n σ) (hv : ∀ i < n, σ i < n) (hs : Set.SurjOn σ (Iio n) (Iio n))
    (hh : ∀ i < n, ∀ j < n, (b i = b j ↔ b' (σ i) = b' (σ j)))
    (hf : Measurable f) :
    (∫ T, f (pick n σ T) ∂slice n m b') = ∫ T, f T ∂slice n m b := by
  rw [slice_integral,slice_integral]
  have hp : Measurable (fun T => f T * yes (Pattern n m b T)) :=
    hf.mul (yes_meas (pat_meas _ _ _))
  have he := integral_map (pick_meas n σ).aemeasurable (hp.aestronglyMeasurable
    (μ:=(law n).map (pick n σ)))
  rw [h.map_eq] at he
  rw [he]
  refine integral_congr_ae (Eventually.of_forall fun T => ?_)
  have heq : Pattern n m b (pick n σ T) ↔ Pattern n m b' T := by
    refine ⟨?_,pattern_cut hv hh⟩
    intro h i hi j hj
    obtain ⟨k,hk,rfl⟩ := hs hi
    obtain ⟨l,hl,rfl⟩ := hs hj
    rw [← hh k hk l hl,← h _ hk _ hl,pick_at hk hl]
  exact congrArg (_ * ·) (congrArg yes (propext heq.symm))

theorem given_sample (hn : 0 < n) (hl : n ≤ l) (hm : m ∈ Ioo (0:ℝ) 1)
    (hv : ∀ i < n, σ i < l) (hi : InjOn σ (Iio n))
    (hh : ∀ i < n, ∀ j < n, (b i = b j ↔ b' (σ i) = b' (σ j)))
    (hf : Measurable f) (hb : ∀ V, |f V| ≤ C) :
    given l m b' (fun V => f (pick n σ V)) = given n m b f := by
  obtain ⟨τ,hτ,hc,he⟩ := complete hl hv hi
  let d : Names := b' ∘ τ
  have hd (i : ℕ) (_ : i < l) (j : ℕ) (_ : j < l) :
      d i = d j ↔ b' (τ i) = b' (τ j) := Iff.rfl
  have hs : Set.SurjOn τ (Iio l) (Iio l) := fun i hi =>
    ⟨τ.symm i,hτ.inv.fn _ hi,τ.apply_symm_apply i⟩
  have hm' : mass l m b' = mass l m d :=
    given_law hc hτ.fn hs hd (f:=fun _ => 1) measurable_const
  have hp : given l m b' (fun V => f (pick n σ V)) = given l m d (fun V => f (pick n id V)) := by
    have heq (T : Shape) : pick n id (pick l τ T) = pick n σ T :=
      (pick_comp (σ:=id) (γ:=τ) (n:=n) (fun _ hi => hi.trans_le hl) T).trans (pick_congr he T)
    have h₁ := given_law (m:=m) (f:=fun V => f (pick n id V)) hc hτ.fn hs hd
      (hf.comp (pick_meas _ _))
    simp_rw [heq] at h₁
    rw [given,given,h₁,hm']
  have heq : slice n m d = slice n m b := by
    unfold slice
    congr 1
    ext T
    simp only [mem_ofPred_eq,Pattern]
    refine forall_congr' fun i => forall_congr' fun hi =>
      forall_congr' fun j => forall_congr' fun hj => ?_
    simp only [d,Function.comp_apply,he _ hi,he _ hj,hh i hi j hj]
  rw [hp,given_prefix hn hl hm d hf hb,given,given,mass,mass,heq]

end
end OddSpin.Tree
