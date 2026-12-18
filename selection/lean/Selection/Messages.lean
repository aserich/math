module
public import Selection.Multi

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {k : ℕ} {W : (Fin k → Q) → ℝ}
  {a b t : ℝ} {μ ν : Trial Q} {p q r : Dist Q}
  {u : Fin k → Dist Q} {i j : Fin k}

def slot (W : (Fin k → Q) → ℝ) (μ : Trial Q) (j : Fin k) : Rate Q :=
  push (batch (av μ) k) (fun u => slice W u j)

theorem messages_eq (t : ℝ) (W : (Fin k → Q) → ℝ) (μ : Trial Q) :
    messages t W μ = t • ∑ j, slot W μ j := by
  ext f
  simp only [messages,slot,push,Pi.smul_apply,smul_eq_mul,Finset.sum_apply]

theorem messages_scale (t : ℝ) (W : (Fin k → Q) → ℝ) (μ : Trial Q) :
    messages t W μ = t • messages 1 W μ := by
  rw [messages_eq,messages_eq,one_smul]

theorem messages_add (t s : ℝ) (W : (Fin k → Q) → ℝ) (μ : Trial Q) :
    messages (t+s) W μ = messages t W μ + messages s W μ := by
  rw [messages_eq,messages_eq,messages_eq,add_smul]

@[simp] theorem messages_zero (W : (Fin k → Q) → ℝ) (μ : Trial Q) :
    messages 0 W μ = 0 := by rw [messages_eq,zero_smul]

theorem messages_mass (t : ℝ) (W : (Fin k → Q) → ℝ) (μ : Trial Q) :
    mass (messages t W μ) = t * k := by
  simp only [mass,messages,((av_mean μ).iid k).const,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one]

theorem slot_mean (W : (Fin k → Q) → ℝ) (μ : Trial Q) (j : Fin k) :
    Mean (slot W μ j) := ((av_mean μ).iid k).map (slice_u W j)

theorem slot_valid (hb : 1 ≤ b) (h : ∀ z, W z ∈ Set.Icc 0 b) (μ : Trial Q) (j : Fin k) :
    Valid (slot W μ j) b :=
  ⟨(slot_mean W μ j).toRegular,hb,
   Supports.push_map ((av_mean μ).iid k).pos (slice_u W j) fun u _ => slice_mem h u j⟩

theorem messages_valid (hb : 1 ≤ b) (h : ∀ z, W z ∈ Set.Icc 0 b)
    (ht : 0 ≤ t) (μ : Trial Q) : Valid (messages t W μ) b := by
  rw [messages_eq]
  exact (valid_sum univ hb (fun j _ => slot_valid hb h μ j)).scale ht

theorem messages_reg (t : ℝ) (W : (Fin k → Q) → ℝ) (μ : Trial Q) :
    Regular (messages t W μ) := by
  rw [messages_eq]
  exact (reg_sum univ fun j _ => (slot_mean W μ j).toRegular).scale t

variable {Z : Type} [TopologicalSpace Z] {U : Z → (Fin k → Q) → ℝ}
  {m : Z → Trial Q} {s : Z → ℝ}

theorem messages_var (ht : Continuous s) (h : Continuous U) (hm : Continuous m) :
    Varies fun z => messages (s z) (U z) (m z) := by
  intro A _ a f ha hf
  unfold messages
  refine (ht.comp ha).mul (continuous_finsetSum _ fun i _ => ?_)
  exact Varies.batch_v varies_av k (hm.comp ha)
    (f := fun x u => f x (slice (U (a x)) u i))
    (hf.comp (continuous_fst.prodMk ((slice_ct i).comp
      (((h.comp ha).comp continuous_fst).prodMk continuous_snd))))

theorem energy_ct (h : Continuous U) (hm : Continuous m) :
    Continuous fun z => energy (U z) (m z) :=
  Varies.batch_v varies_av k hm (f := fun z u => phi (multi (U z) u))
    (phi_ct.comp (multi_ct.comp ((h.comp continuous_fst).prodMk continuous_snd)))

theorem energy_nn (h : ∀ z, W z ∈ Set.Icc 0 b) (μ : Trial Q) : 0 ≤ energy W μ :=
  ((av_mean μ).iid k).pos (phi_ct.comp (multi_u W)) fun u _ => phi_nn (multi_bounds h u).1

theorem Below.messages (h : ∀ z, W z ∈ Set.Icc 0 b) (ht : 0 ≤ t) (hm : Below μ ν) :
    Finer (Selection.messages t W μ) (Selection.messages t W ν) := by
  intro f hf
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) ht
  exact batch_change (av_mean μ) (av_mean ν) (g := fun u => f (slice W u j))
    (hf.ct.comp (slice_u W j)) fun i u => hm _ (c_slice h u i j hf)

theorem messages_blur (t s : ℝ) (W : (Fin k → Q) → ℝ) (μ : Trial Q) :
    messages t (blur s W) μ = push (messages t W μ) (blur s) := by
  ext f
  simp only [messages,push,slice_blur]

def response (p : Dist Q) (W : (Fin k → Q) → ℝ) (t : ℝ) (L : Rate Q)
    (μ : Trial Q) := update p (L + messages t W μ)

def value (p : Dist Q) (W : (Fin k → Q) → ℝ) (t : ℝ) (L : Rate Q) (μ : Trial Q) :=
  cost p (L + messages t W μ) - ((k:ℝ)-1) * t * energy W μ

@[simp] theorem value_zero (p : Dist Q) (W : (Fin k → Q) → ℝ) (t : ℝ) (μ : Trial Q) :
    value p W t 0 μ = bethe p W t μ := by rw [value,zero_add]; rfl

variable {G : Z → Rate Q}

theorem response_ct (p : Dist Q) (ht : Continuous s) (h : Continuous U) (hm : Continuous m)
    (g : Varies G) (l : ∀ z, Valid (G z) b) (w : ∀ z i, U z i ∈ Set.Icc 0 b)
    (t0 : ∀ z, 0 ≤ s z) :
    Continuous fun z => response p (U z) (s z) (G z) (m z) := by
  have v : Varies (fun z => G z + messages (s z) (U z) (m z)) := by
    intro A _ a f ha hf
    exact (g ha hf).add (messages_var ht h hm ha hf)
  exact Varies.update_ct @v (fun z => (l z).plus
    (messages_valid (l z).ge (w z) (t0 z) _)) continuous_const

theorem value_ct (p : Dist Q) (ht : Continuous s) (h : Continuous U) (hm : Continuous m)
    (g : Varies G) (l : ∀ z, Valid (G z) b) (w : ∀ z i, U z i ∈ Set.Icc 0 b)
    (t0 : ∀ z, 0 ≤ s z) :
    Continuous fun z => value p (U z) (s z) (G z) (m z) := by
  have v : Varies (fun z => G z + messages (s z) (U z) (m z)) := by
    intro A _ a f ha hf
    exact (g ha hf).add (messages_var ht h hm ha hf)
  exact (Varies.cost_ct @v (fun z => (l z).plus
    (messages_valid (l z).ge (w z) (t0 z) _)) continuous_const).sub
      ((continuous_const.mul ht).mul (energy_ct h hm))

end
end Selection

