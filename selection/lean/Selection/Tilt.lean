module
public import Selection.Raw

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {E E' : Eval X} {F : Eval Y} {S : Set X} {T : Set Y}

def tilt (E : Eval X) (w : X → ℝ) : Eval X := fun f => E (fun x => w x * f x)

omit [TopologicalSpace X] in
theorem tilt_mass (E : Eval X) (w : X → ℝ) : mass (tilt E w) = E w := by
  simp only [mass,tilt,mul_one]

theorem Regular.tilt (r : Regular E) {w : X → ℝ} (h : Continuous w) :
    Regular (Selection.tilt E w) where
  add := by
    intro f g hf hg
    unfold Selection.tilt
    simp only [mul_add]
    exact r.add (h.mul hf) (h.mul hg)
  left := by
    intro c f hf
    unfold Selection.tilt
    rw [← r.left (f := fun x => w x * f x) c (h.mul hf)]
    exact congrArg E (funext fun _ => mul_left_comm _ _ _)
  vary := by
    intro A _ f hf
    exact r.vary (f := fun a x => w x * f a x) ((h.comp continuous_snd).mul hf)
  swap := by
    intro A _ U hu k g hg
    unfold Selection.tilt
    rw [← r.swap hu k (g := fun x a => w x * g x a) ((h.comp continuous_fst).mul hg)]
    exact congrArg E (funext fun x => (hu.left _ (f := g x)
      (hg.comp (continuous_const.prodMk continuous_id))).symm)

theorem Supports.tilt (p : Supports E S) {w : X → ℝ} (h : Continuous w)
    (hn : ∀ x ∈ S, 0 ≤ w x) : Supports (Selection.tilt E w) S :=
  fun {_} hf hg => p (h.mul hf) fun x hx => mul_nonneg (hn x hx) (hg x hx)

theorem tilt_add (r : Regular E) {w z : X → ℝ} (h : Continuous w) (k : Continuous z)
    (f : X → ℝ) (hf : Continuous f) :
    tilt E (fun x => w x + z x) f = (tilt E w + tilt E z) f := by
  simp only [tilt,add_mul,Pi.add_apply]
  exact r.add (h.mul hf) (k.mul hf)

section
variable {A : Type} {L K : Rate A} {a b : ℝ} {w : (A → ℝ) → ℝ}

/-- The interval restriction records the lower bound used in log-evidence
    concentration, separately from the nonnegative channel calculus. -/
structure Marked (L : Rate A) (a b : ℝ) : Prop extends Valid L b where
  floor : 0 ≤ a
  slab : Supports L (box A a b)

theorem marked_of_support (r : Regular L) (ha : 0 ≤ a) (hb : 1 ≤ b)
    (h : Supports L (box A a b)) : Marked L a b :=
  ⟨⟨r,hb,h.mono (T := box A 0 b) (fun {_} hw i => ⟨ha.trans (hw i).1,(hw i).2⟩)⟩,ha,h⟩

theorem Marked.plus (r : Marked L a b) (s : Marked K a b) : Marked (L+K) a b :=
  ⟨r.toValid.plus s.toValid,r.floor,Supports.add_s r.slab s.slab⟩

theorem Marked.scale (r : Marked L a b) {c : ℝ} (hc : 0 ≤ c) : Marked (c • L) a b :=
  ⟨r.toValid.scale hc,r.floor,Supports.scale r.slab hc⟩

theorem Marked.zero (ha : 0 ≤ a) (hb : 1 ≤ b) : Marked (0 : Rate A) a b :=
  ⟨Valid.zero hb,ha,zero_support⟩

theorem Marked.single (ha : 0 ≤ a) (hb : 1 ≤ b) {v : A → ℝ} (h : v ∈ box A a b) :
    Marked (point v) a b := marked_of_support (point_reg _) ha hb (point_support h)

theorem Marked.tilted (r : Marked L a b) (h : Continuous w)
    (hw : ∀ v, 0 ≤ v → 0 ≤ w v) : Marked (tilt L w) a b :=
  marked_of_support (r.toRegular.tilt h) r.floor r.ge
    (Supports.tilt r.slab h fun v hv => hw v fun i => r.floor.trans (hv i).1)

theorem Marked.condition (r : Marked L a b) (i : A) :
    Marked (tilt L (fun v => v i)) a b :=
  r.tilted (continuous_apply i) fun _ hv => hv i

end

end
end Selection

