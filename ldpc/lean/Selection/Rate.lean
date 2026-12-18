module
public import Selection.Growth

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S : Type} {u v : S → ℝ} {L K : Rate S} {a b c : ℝ} {f g : (S → ℝ) → ℝ}

def box (S : Type) (a b : ℝ) := {u : S → ℝ | ∀ i, u i ∈ Set.Icc a b}

structure Valid (L : Rate S) (b : ℝ) : Prop extends Regular L where
  ge : 1 ≤ b
  supp : Supports L (box S 0 b)

theorem box_nn (hv : v ∈ box S 0 b) : 0 ≤ v := fun i => (hv i).1

theorem box_abs (hv : v ∈ box S 0 b) (i : S) : |v i| ≤ b :=
  (abs_of_nonneg (hv i).1).trans_le (hv i).2

theorem box_widen (h : a ≤ b) : box S 0 a ⊆ box S 0 b :=
  fun _ hv i => ⟨(hv i).1,(hv i).2.trans h⟩

theorem Valid.nn (r : Valid L b) : 0 ≤ b := zero_le_one.trans r.ge

theorem Valid.mass_nn (r : Valid L b) : 0 ≤ mass L := Supports.mass_nn r.supp

theorem Valid.widen (r : Valid L a) (h : a ≤ b) : Valid L b :=
  ⟨r.toRegular,r.ge.trans h,Supports.mono r.supp (box_widen h)⟩

theorem Valid.plus (r : Valid L b) (s : Valid K b) : Valid (L+K) b :=
  ⟨r.add_reg s.toRegular,r.ge,Supports.add_s r.supp s.supp⟩

theorem Valid.scale (r : Valid L b) (h : 0 ≤ c) : Valid (c • L) b :=
  ⟨r.toRegular.scale c,r.ge,Supports.scale r.supp h⟩

theorem Valid.zero (h : 1 ≤ b) : Valid (0 : Rate S) b :=
  ⟨zero_reg,h,zero_support⟩

theorem Valid.point (h : 1 ≤ b) (hv : v ∈ box S 0 b) : Valid (Selection.point v) b :=
  ⟨point_reg _,h,point_support hv⟩

theorem valid_sum {I : Type*} {G : I → Rate S} (s : Finset I)
    (hb : 1 ≤ b) (h : ∀ i ∈ s, Valid (G i) b) : Valid (∑ i ∈ s, G i) b :=
  ⟨reg_sum _ fun _ hi => (h _ hi).toRegular,hb,support_sum _ fun _ hi => (h _ hi).supp⟩

theorem Valid.probe (r : Valid L b) (i : S) :
    L (fun v => v i) ∈ Set.Icc 0 (b * mass L) := by
  constructor
  · exact r.supp (continuous_apply i) fun _ hw => (hw i).1
  rw [← r.const]
  exact Supports.le r.supp r.toRules (continuous_apply i) continuous_const fun _ hw => (hw i).2

/-- The product of a word of likelihood vectors. -/
def word {d : ℕ} (v : Fin d → S → ℝ) : S → ℝ := fun i => ∏ j, v j i

theorem word_ct (d : ℕ) : Continuous (word (S := S) (d := d)) :=
  continuous_pi fun i => continuous_finsetProd _ fun j _ =>
    (continuous_apply i).comp (continuous_apply j)

@[simp] theorem word_empty (v : Fin 0 → S → ℝ) : word v = 1 := by
  ext i
  simp [word]

@[simp] theorem word_cons {d : ℕ} (x : S → ℝ) (v : Fin d → S → ℝ) :
    word (Fin.cons x v) = x * word v := by
  ext i
  simp [word,Fin.prod_univ_succ]

theorem word_box {d : ℕ} {w : Fin d → S → ℝ}
    (hw : ∀ j, w j ∈ box S 0 b) : word w ∈ box S 0 (b^d) := by
  intro i
  refine ⟨prod_nonneg (fun j _ => (hw j i).1),?_⟩
  simpa [word] using Finset.prod_le_prod₀ (s := univ) (f := fun j => w j i) (g := fun _ => b)
    (fun j _ => (hw j i).1) (fun j _ => (hw j i).2)

def steps (L : Rate S) (d : ℕ) (f : (S → ℝ) → ℝ) (u : S → ℝ) :=
  batch L d fun v => f (u * word v)

@[simp] theorem steps_zero (L : Rate S) (f : (S → ℝ) → ℝ) (u : S → ℝ) :
    steps L 0 f u = f u := by simp [steps,batch]

theorem steps_succ (L : Rate S) (d : ℕ) (f : (S → ℝ) → ℝ) (u : S → ℝ) :
    steps L (d+1) f u = L fun v => steps L d f (u * v) := by
  simp only [steps,batch,word_cons,mul_assoc]

@[simp] theorem steps_one (L : Rate S) (f : (S → ℝ) → ℝ) (u : S → ℝ) :
    steps L 1 f u = L fun v => f (u * v) := by simp [steps_succ]

theorem Regular.steps_ct (r : Regular L) (d : ℕ) (hf : Continuous f) :
    Continuous (steps L d f) := by
  exact (r.batch_reg d).vary (f := fun u v => f (u * word v))
    (hf.comp (continuous_fst.mul ((word_ct d).comp continuous_snd)))

theorem Varies.steps_ct {Z : Type} [TopologicalSpace Z] {G : Z → Rate S}
    (r : Varies G) (d : ℕ) {p : Z → S → ℝ} (hp : Continuous p)
    (hf : Continuous f) : Continuous fun z => steps (G z) d f (p z) := by
  exact Varies.batch_v @r d (a := id) (f := fun z v => f (p z * word v)) continuous_id
    (hf.comp ((hp.comp continuous_fst).mul ((word_ct d).comp continuous_snd)))

theorem Valid.steps_le (r : Valid L b) (d : ℕ) (hf : Continuous f) (hg : Continuous g)
    (hu : 0 ≤ u) (h : ∀ v, 0 ≤ v → f v ≤ g v) :
    steps L d f u ≤ steps L d g u := by
  exact Supports.le (Supports.batch_s r.supp r.toRegular d) (r.batch_reg d).toRules
    (hf.comp (continuous_const.mul (word_ct d))) (hg.comp (continuous_const.mul (word_ct d)))
    (fun _ hv => h _ (mul_nonneg hu (box_nn (word_box hv))))

variable [Fintype S]
theorem Valid.steps_bound (r : Valid L b) (d : ℕ) (hf : Continuous f)
    {C U : ℝ} (h : Quad f C) (hU : 1 ≤ U) (hu : vol u ≤ U) :
    |steps L d f u| ≤ C * U^2 * (b^2 * mass L)^d := by
  have hd := one_le_pow₀ (n := d) r.ge
  have hx := Supports.bound (Supports.batch_s r.supp r.toRegular d) (r.batch_reg d).toRules
    (f := fun v => f (u * word v)) (hf.comp (continuous_const.mul (word_ct d)))
    (c := C * (U * b ^ d)^2) (fun v hv =>
      h (one_le_mul_of_one_le_of_one_le hU hd) ((vol_mul u (box_abs (word_box hv))).trans
        (mul_le_mul_of_nonneg_right hu (zero_le_one.trans hd))))
  rw [mass_batch r.toRules] at hx
  exact hx.trans_eq (by rw [mul_pow,mul_pow,← pow_mul, ← pow_mul, Nat.mul_comm d 2]; ring)

end
end Selection

