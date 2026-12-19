module

public import OddSpin.MeshLevels

@[expose] public section
open MeasureTheory
namespace OddSpin.OneStep
open Twist

noncomputable section

/-! Bounds uniform even as the last positive exponent goes to zero. -/

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
variable {a m e f : ℝ} {n : ℕ}

def interval (n : ℕ) := Set.Icc (-((n:ℝ)*Real.log 2)) ((n:ℝ)*Real.log 2)

lemma normalize_mem (h : Small a m) {v : ℝ}
    (hv : v ∈ Set.Icc ((lower n)^m) ((upper n)^m)) :
    Real.log v / m ∈ interval n := by
  have hh := log_mem (Real.rpow_pos_of_pos (lower_pos n) m) hv
  have hu : 0 < upper n := by unfold upper; positivity
  rw [Real.log_rpow (lower_pos n),Real.log_rpow hu,lower,upper,Real.log_pow,
    Real.log_pow,one_div,Real.log_inv] at hh
  exact ⟨(le_div_iff₀ h.interior).mpr (by linarith [hh.1]),
    (div_le_iff₀ h.interior).mpr (by linarith [hh.2])⟩

lemma to_power (h : Small a m) {x : ℝ} (hx : x ∈ Set.Icc (1/2:ℝ) 2) :
    x^m ∈ Set.Icc ((1/2:ℝ)^m) ((2:ℝ)^m) :=
  ⟨Real.rpow_le_rpow (by norm_num) hx.1 h.interior.le,
    Real.rpow_le_rpow (by linarith [hx.1]) hx.2 h.interior.le⟩

lemma pow_edge (h : Small a m) {x b : ℝ} (hx : |x| ≤ a) (hb : |b| ≤ 1) :
    edgePair m x b ∈ Set.Icc ((1/2:ℝ)^m) ((2:ℝ)^m) := by
  exact mix_mem hb (to_power h (by constructor <;> linarith [abs_le.mp hx,h.small]))
    (to_power h (by constructor <;> linarith [abs_le.mp hx,h.small]))

variable (X : Base Ω S) (t : Tilt Ω S)

lemma edge_log_range (h : Small a m) (he : |e| ≤ 1) (w : Ω) :
    Real.log (edgePower X t a m e w) / m ∈ interval 1 := by
  apply normalize_mem h
  simp only [lower,upper,pow_one]
  apply int_mem
  · unfold edgePair; fun_prop
  · exact fun _ => pow_edge h (h.scaled (X.bound _ _)) (sign_bias he (t.bound _ _))

lemma pow_two (h : Small a m) {z x y t r : ℝ}
    (hz : |z| ≤ 1) (hx : |x| ≤ a) (hy : |y| ≤ a) (ht : |t| ≤ 1) (hr : |r| ≤ 1) :
    two m z x y t r ∈ Set.Icc ((1/2:ℝ)^m) ((2:ℝ)^m) := by
  have he {v w : ℝ} (hv : |v| ≤ a) (hw : |w| ≤ a) :
      (1+perturb z v w)^m ∈ Set.Icc ((1/2:ℝ)^m) ((2:ℝ)^m) := by
    apply to_power h
    have hh := abs_le.mp (perturb_bound hz hv hw h.le_one)
    constructor <;> linarith [h.small]
  have hn : |-x| ≤ a := by rwa [abs_neg]
  have hn' : |-y| ≤ a := by rwa [abs_neg]
  exact mix_mem ht (mix_mem hr (he hx hy) (he hx hn')) (mix_mem hr (he hn hy) (he hn hn'))

lemma pair_power_range (h : Small a m) (he : |e| ≤ 1) (hf : |f| ≤ 1) (i j : Ω)
    {z : ℝ} (hz : |z| ≤ 1) :
    pairPower X t a m e f i j z ∈ Set.Icc ((1/2:ℝ)^m) ((2:ℝ)^m) := by
  apply int_mem
  · unfold pairIntegrand two perturb
    fun_prop
  · exact fun _ => pow_two h hz (h.scaled (X.bound _ _)) (h.scaled (X.bound _ _))
      (sign_bias he (t.bound _ _)) (sign_bias hf (t.bound _ _))

lemma partition_mem (h : Small a m) {x : Fin n → ℝ} (hx : ∀ i, |x i| ≤ a)
    (b : Fin n → Bool) : partition x b ∈ Set.Icc (lower n) (upper n) := by
  have h₀ (i) : |sign (b i) * x i| ≤ a := by simpa [abs_mul] using hx i
  have hu : up x b ∈ Set.Icc (lower n) (upper n) :=
    bounds_prod (x := fun i => 1 + sign (b i)*x i) fun i => by
      constructor <;> linarith [abs_le.mp (h₀ i), h.small]
  have hd : down x b ∈ Set.Icc (lower n) (upper n) :=
    bounds_prod (x := fun i => 1 - sign (b i)*x i) fun i => by
      constructor <;> linarith [abs_le.mp (h₀ i), h.small]
  unfold partition
  constructor <;> linarith [hu.1,hu.2,hd.1,hd.2]

lemma star_log_range (h : Small a m) (he : |e| ≤ 1) (hf : |f| ≤ 1)
    (i j : Ω) (w : Fin n → Ω) (r : Fin n → Bool) :
    Real.log (starPower X t a m e f i j w r) / m ∈ interval (n+1) := by
  apply normalize_mem h
  have hi := bg_int X t h w r (g := pairPower X t a m e f i j) (by fun_prop)
    (fun z hz => pairPower_mem X t h hz he hf i j)
  have hh (s : Fin n → S) :
      bg m (factors X a w s) (orient t w r s) (pairPower X t a m e f i j) ∈
      Set.Icc (lower (n+1)^m) (upper (n+1)^m) := by
    apply convex_mem (weight_nn (orient_bdd _ _ _ _)) (weight_sum _)
    intro b
    have h₁ := partition_mem h (factors_bdd X h w s) b
    have h₂ := pair_power_range X t h he hf i j
      (bounds_values h (factors_bdd X h w s) b).2
    have hlo : lower (n+1) = lower n * (1/2) := pow_succ _ _
    have hhi : upper (n+1) = upper n * 2 := pow_succ _ _
    have hl := lower_pos n
    have hu : 0 < upper n := by unfold upper; positivity
    have hx := hl.trans_le h₁.1
    rw [hlo,hhi,Real.mul_rpow hl.le (by norm_num),Real.mul_rpow hu.le (by norm_num)]
    exact ⟨mul_le_mul (Real.rpow_le_rpow hl.le h₁.1 h.interior.le) h₂.1 (by positivity)
      (Real.rpow_nonneg hx.le _),
      mul_le_mul (Real.rpow_le_rpow hx.le h₁.2 h.interior.le) h₂.2
        ((by positivity : (0:ℝ) ≤ (1/2:ℝ)^m).trans h₂.1) (by positivity)⟩
  exact ⟨int_low hi (fun s => (hh s).1),int_high hi (fun s => (hh s).2)⟩

end
end OddSpin.OneStep
