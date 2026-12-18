module
public import Selection.Regular

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {X Y : Type}
variable {E E' : Eval X} {F : Eval Y} {S : Set X} {T : Set Y}

def point (x : X) : Eval X := fun f => f x
def push (E : Eval X) (v : X → Y) : Eval Y := fun f => E fun x => f (v x)
def pair (E : Eval X) (F : Eval Y) : Eval (X × Y) := fun f => E fun x => F fun y => f (x,y)

@[simp] theorem mass_point (x : X) : mass (point x) = 1 := rfl
@[simp] theorem mass_zero : mass (0 : Eval X) = 0 := rfl
@[simp] theorem mass_smul (c : ℝ) : mass (c • E) = c * mass E := rfl
@[simp] theorem mass_add : mass (E + E') = mass E + mass E' := rfl
@[simp] theorem mass_push (E : Eval X) (v : X → Y) : mass (push E v) = mass E := rfl
@[simp] theorem mass_av {Q : Type} [Fintype Q] (μ : Trial Q) : mass (av μ) = 1 :=
  av_const _ _
variable [TopologicalSpace X]
theorem mass_pair (r : Rules E) : mass (pair E F) = mass E * mass F :=
  (r.const (mass F)).trans (mul_comm _ _)

variable [TopologicalSpace Y]
theorem point_reg (x : X) : Regular (point x) where
  add := by intros; rfl
  left := by intros; rfl
  vary := by
    intro A _ f hf
    exact hf.comp (continuous_id.prodMk continuous_const)
  swap := by intro A _ U h k g hg; rfl

theorem point_support {x : X} (h : x ∈ S) : Supports (point x) S :=
  fun {_} _ hn => hn _ h

theorem zero_reg : Regular (0 : Eval X) where
  add := by intros; simp
  left := by intros; simp
  vary := by intros; exact continuous_const
  swap := by intro A _ U h k g hg; exact h.zero.symm

theorem zero_support : Supports (0 : Eval X) S := fun {_} _ _ => le_rfl

theorem Regular.push_map (r : Regular E) {v : X → Y} (h : Continuous v) :
    Regular (push E v) where
  add := fun hf hg => r.add (hf.comp h) (hg.comp h)
  left := fun c _ hf => r.left c (hf.comp h)
  vary := by
    intro A _ f hf
    exact r.vary (f := fun a x => f a (v x))
      (hf.comp (continuous_fst.prodMk (h.comp continuous_snd)))
  swap := by
    intro A _ U hn k g hg
    exact r.swap hn k (g := fun x a => g (v x) a)
      (hg.comp ((h.comp continuous_fst).prodMk continuous_snd))

theorem Supports.push_map (p : Supports E S) {v : X → Y} (hv : Continuous v)
    (h : ∀ x ∈ S, v x ∈ T) : Supports (push E v) T :=
  fun {_} hf hn => p (hf.comp hv) fun x hx => hn _ (h x hx)

theorem Regular.add_reg (r : Regular E) (s : Regular E') : Regular (E + E') where
  add := by
    intro f g hf hg
    simp only [Pi.add_apply,r.add hf hg,s.add hf hg]
    ac_rfl
  left := by
    intro c f hf
    simp only [Pi.add_apply,r.left c hf,s.left c hf,mul_add]
  vary := by
    intro A _ f hf
    exact (r.vary hf).add (s.vary hf)
  swap := by
    intro A _ U h k g hg
    simp only [Pi.add_apply,r.swap h k hg,s.swap h k hg]
    have hv : Continuous (Function.uncurry (fun a x => g x a)) := hg.comp continuous_swap
    exact (h.add (r.vary hv) (s.vary hv)).symm

theorem Supports.add_s (p : Supports E S) (q : Supports E' S) : Supports (E+E') S :=
  fun {_} hf h => add_nonneg (p hf h) (q hf h)

theorem Regular.scale (r : Regular E) (c : ℝ) : Regular (c • E) where
  add := by
    intro f g hf hg
    simp only [Pi.smul_apply,smul_eq_mul,r.add hf hg,mul_add]
  left := by
    intro d f hf
    simp only [Pi.smul_apply,smul_eq_mul,r.left d hf]
    exact mul_left_comm _ _ _
  vary := by
    intro A _ f hf
    exact continuous_const.mul (r.vary hf)
  swap := by
    intro A _ U h k g hg
    simp only [Pi.smul_apply,smul_eq_mul,r.swap h k hg]
    have hv : Continuous (Function.uncurry (fun a x => g x a)) := hg.comp continuous_swap
    exact (h.left c (r.vary hv)).symm

theorem Supports.scale (p : Supports E S) {c : ℝ} (hc : 0 ≤ c) : Supports (c • E) S :=
  fun {_} hf h => mul_nonneg hc (p hf h)

theorem reg_sum {I : Type*} {G : I → Eval X} (s : Finset I)
    (h : ∀ i ∈ s, Regular (G i)) : Regular (∑ i ∈ s, G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero_reg (X := X))
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact (h _ (mem_insert_self _ _)).add_reg (ih (fun i hi => h _ (mem_insert_of_mem hi)))

theorem support_sum {I : Type*} {G : I → Eval X} (s : Finset I)
    (h : ∀ i ∈ s, Supports (G i) S) : Supports (∑ i ∈ s, G i) S := by
  intro f hf hn
  rw [Finset.sum_apply]
  exact Finset.sum_nonneg fun i hi => h i hi hf hn

end
end Selection

