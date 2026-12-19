module

public import OddSpin.Background

@[expose] public section
open MeasureTheory
namespace OddSpin.OneStep
open Twist
noncomputable section

/-! Power integral for n+2 incident interactions, before taking the log. -/

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
variable (X : Base Ω S) (t : Tilt Ω S)
variable {n : ℕ} {a m e f : ℝ}

def seeds (X : Base Ω S) (n : ℕ) := Measure.pi (fun _ : Fin n => X.inner)
instance (n : ℕ) : IsProbabilityMeasure (seeds X n) := by unfold seeds; infer_instance

def factors (X : Base Ω S) (a : ℝ) (w : Fin n → Ω) (s : Fin n → S) :=
  fun i => a * X.spin (w i) (s i)
def orient (t : Tilt Ω S) (w : Fin n → Ω) (r : Fin n → Bool) (s : Fin n → S) :=
  fun i => sign (r i) * t.bias (w i) (s i)

def integrate (X : Base Ω S) (t : Tilt Ω S) (a m : ℝ) (w : Fin n → Ω)
    (r : Fin n → Bool) (g : ℝ → ℝ) :=
  ∫ s, bg m (factors X a w s) (orient t w r s) g ∂seeds X n

def starPower (a m e f : ℝ) (i j : Ω) (w : Fin n → Ω) (r : Fin n → Bool) :=
  integrate X t a m w r (pairPower X t a m e f i j)

/-- After averaging away only the last n disorder signs. -/
def reduced (a m e f : ℝ) (i j : Ω) (w : Fin n → Ω) :=
  integrate X 0 a m w (fun _ => false) (pairPower X t a m e f i j)

def mass (a m : ℝ) (w : Fin n → Ω) := integrate X 0 a m w (fun _ => false) (fun _ => 1)

@[simp] lemma orient_zero (w : Fin n → Ω) (r : Fin n → Bool) (s : Fin n → S) :
    orient (0 : Tilt Ω S) w r s = 0 := by ext; simp [orient]

lemma factors_bdd (h : Small a m) (w : Fin n → Ω) (s : Fin n → S) (i : Fin n) :
    |factors X a w s i| ≤ a := h.scaled (X.bound _ _)

lemma orient_bdd (w : Fin n → Ω) (r : Fin n → Bool) (s : Fin n → S) (i : Fin n) :
    |orient t w r s i| ≤ 1 := sign_bias (abs_sign _).le (t.bound _ _)

variable {A : Type*} [MeasurableSpace A]

@[fun_prop] lemma factors_meas (a : ℝ) {w : A → Fin n → Ω} {s : A → Fin n → S}
    (hw : Measurable w) (hs : Measurable s) (i : Fin n) :
    Measurable (fun l => factors X a (w l) (s l) i) := by unfold factors; fun_prop

@[fun_prop] lemma orient_meas {w : A → Fin n → Ω} {s : A → Fin n → S}
    (hw : Measurable w) (hs : Measurable s) (r : Fin n → Bool) (i : Fin n) :
    Measurable (fun l => orient t (w l) r (s l) i) := by unfold orient; fun_prop

@[fun_prop] lemma partition_meas {x : A → Fin n → ℝ} (hx : Measurable x) (b : Fin n → Bool) :
    Measurable (fun l => partition (x l) b) := by unfold partition up down; fun_prop

@[fun_prop] lemma mean_meas {x : A → Fin n → ℝ} (hx : Measurable x) (b : Fin n → Bool) :
    Measurable (fun l => mean (x l) b) := by unfold mean up down; fun_prop

@[fun_prop] lemma weight_meas {q : A → Fin n → ℝ} (hq : Measurable q) (b : Fin n → Bool) :
    Measurable (fun l => weight (q l) b) := by unfold weight; fun_prop

lemma bg_meas (m : ℝ) {x q : A → Fin n → ℝ} (hx : Measurable x) (hq : Measurable q)
    {g : A → ℝ → ℝ} (hg : Measurable (fun p : A × ℝ => g p.1 p.2)) :
    Measurable (fun l => bg m (x l) (q l) (g l)) := by
  unfold bg
  apply Finset.measurable_sum
  intro b _
  exact (weight_meas hq b).mul (((partition_meas hx b).pow_const m).mul
    (hg.comp (measurable_id.prodMk (mean_meas hx b))))

lemma integrate_meas (a m : ℝ) {w : A → Fin n → Ω} (hw : Measurable w)
    (r : Fin n → Bool) {g : A → ℝ → ℝ} (hg : Measurable (fun p : A × ℝ => g p.1 p.2)) :
    Measurable (fun x => integrate X t a m (w x) r (g x)) := by
  unfold integrate
  apply meas_int
  refine bg_meas _ (measurable_pi_iff.mpr fun i => by fun_prop)
    (measurable_pi_iff.mpr fun i => by fun_prop) ?_
  exact hg.comp (measurable_fst.fst.prodMk measurable_snd)

@[fun_prop] lemma starPower_meas (a m e f : ℝ) {i j : A → Ω} {w : A → Fin n → Ω}
    (hi : Measurable i) (hj : Measurable j) (hw : Measurable w) (r : Fin n → Bool) :
    Measurable (fun x => starPower X t a m e f (i x) (j x) (w x) r) := by
  unfold starPower
  apply integrate_meas _ _ _ _ hw
  fun_prop

lemma bg_int (h : Small a m) (w : Fin n → Ω) (r : Fin n → Bool)
    {g : ℝ → ℝ} (hgm : Measurable g) (hg : ∀ z, |z| ≤ 1 → g z ∈ Set.Icc (1/2:ℝ) 2) :
    Integrable (fun s => bg m (factors X a w s) (orient t w r s) g) (seeds X n) := by
  refine int_between ?_ (fun s => bg_bounds h (factors_bdd X h w s) (orient_bdd t w r s) hg)
  refine bg_meas _ (measurable_pi_iff.mpr fun i => by fun_prop)
    (measurable_pi_iff.mpr fun i => by fun_prop) ?_
  exact hgm.comp measurable_snd

lemma integrate_mem (h : Small a m) (w : Fin n → Ω) (r : Fin n → Bool)
    {g : ℝ → ℝ} (hgm : Measurable g) (hg : ∀ z, |z| ≤ 1 → g z ∈ Set.Icc (1/2:ℝ) 2) :
    integrate X t a m w r g ∈ Set.Icc (lower (n+1)) (upper (n+1)) :=
  let hi := bg_int X t h w r hgm hg
  ⟨int_low hi (fun s => (bg_bounds h (factors_bdd X h w s) (orient_bdd t w r s) hg).1),
   int_high hi (fun s => (bg_bounds h (factors_bdd X h w s) (orient_bdd t w r s) hg).2)⟩

lemma starPower_mem (h : Small a m) (he : |e| ≤ 1) (hf : |f| ≤ 1)
    (i j : Ω) (w : Fin n → Ω) (r : Fin n → Bool) :
    starPower X t a m e f i j w r ∈ Set.Icc (lower (n+1)) (upper (n+1)) :=
  integrate_mem X t h w r (by fun_prop) fun _ hz => pairPower_mem X t h hz he hf i j

lemma reduced_mem (h : Small a m) (he : |e| ≤ 1) (hf : |f| ≤ 1)
    (i j : Ω) (w : Fin n → Ω) :
    reduced X t a m e f i j w ∈ Set.Icc (lower (n+1)) (upper (n+1)) :=
  integrate_mem X 0 h w (fun _ => false) (by fun_prop)
    fun _ hz => pairPower_mem X t h hz he hf i j

lemma mass_pos (h : Small a m) (w : Fin n → Ω) : 0 < mass X a m w :=
  (lower_pos _).trans_le
    (integrate_mem X 0 h w (fun _ => false) (g := fun _ => 1) measurable_const
      (by intros; constructor <;> norm_num)).1

lemma average_power (h : Small a m) (he : |e| ≤ 1) (hf : |f| ≤ 1)
    (i j : Ω) (w : Fin n → Ω) :
    ∑ r, fair n r * starPower X t a m e f i j w r = reduced X t a m e f i j w := by
  unfold starPower reduced integrate
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum]
  · apply integral_congr_ae
    filter_upwards with s
    rw [orient_zero]
    exact bg_erase m _ (fun l => t.bias (w l) (s l)) _
  · intro r _
    apply Integrable.const_mul
    exact bg_int X t h _ _ (by fun_prop) fun _ hz => pairPower_mem X t h hz he hf i j

end
end OddSpin.OneStep
