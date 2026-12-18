module
public import Selection.Linear

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {E E' : Eval X} {F : Eval Y} {S : Set X} {T : Set Y}

theorem Rules.outer (r : Rules F) {f : X × Y → ℝ} (h : Continuous f) :
    Continuous fun x => F fun y => f (x,y) :=
  r.vary (f := fun x y => f (x,y)) h

theorem Regular.pair (r : Regular E) (s : Regular F) :
    Regular (Selection.pair E F) where
  add := by
    intro f g hf hg
    unfold Selection.pair
    rw [← r.add (s.outer hf) (s.outer hg)]
    exact congrArg E (funext fun x => s.add
      (hf.comp (continuous_const.prodMk continuous_id))
      (hg.comp (continuous_const.prodMk continuous_id)))
  left := by
    intro c f hf
    unfold Selection.pair
    rw [← r.left c (s.outer hf)]
    exact congrArg E (funext fun x => s.left c
      (hf.comp (continuous_const.prodMk continuous_id)))
  vary := by
    intro A _ f hf
    exact r.vary (f := fun a x => F fun y => f a (x,y))
      (s.vary (f := fun ax : A × X => fun y => f ax.1 (ax.2,y))
        (hf.comp ((continuous_fst.fst).prodMk (continuous_fst.snd.prodMk continuous_snd))))
  swap := by
    intro A _ U h k g hg
    unfold Selection.pair
    have hc : Continuous (Function.uncurry (fun x a => F fun y => g (x,y) a)) :=
      s.vary (f := fun xa : X × A => fun y => g (xa.1,y) xa.2)
        (hg.comp ((continuous_fst.fst.prodMk continuous_snd).prodMk continuous_fst.snd))
    rw [← r.swap h k hc]
    exact congrArg E (funext fun x => s.swap h k (g := fun y a => g (x,y) a)
      (hg.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)))

theorem Supports.pair (p : Supports E S) (q : Supports F T) (s : Rules F) :
    Supports (Selection.pair E F) (S ×ˢ T) := by
  intro f hf hn
  refine p (s.outer hf) fun x hx => ?_
  exact q (hf.comp (continuous_const.prodMk continuous_id)) fun y hy => hn _ ⟨hx,hy⟩

/-- Weak continuity of varying averages, allowing the integrand to vary jointly. -/
def Varies (G : Z → Eval X) : Prop :=
  ∀ {A : Type} [TopologicalSpace A] {a : A → Z} {f : A → X → ℝ},
    Continuous a → Continuous (Function.uncurry f) → Continuous fun z => G (a z) (f z)

theorem varies_av {Q : Type} [Fintype Q] : Varies (fun μ : Trial Q => av μ) :=
  fun {_} _ {_} {_} h k => av_vary h k

theorem Rules.fixed (r : Rules E) : Varies (fun _ : Z => E) :=
  fun {_} _ {_} {_} _ h => r.vary h

variable {G G' : Z → Eval X} {H : Z → Eval Y}

theorem Varies.ct (r : Varies G) {f : X → ℝ} (hf : Continuous f) :
    Continuous fun z => G z f :=
  r (f := fun _ => f) continuous_id (hf.comp continuous_snd)

theorem Varies.add (r : Varies G) (s : Varies G') :
    Varies (fun z => G z + G' z) :=
  fun {_} _ {_} {_} h k => (r h k).add (s h k)

theorem Varies.scale (r : Varies G) {c : Z → ℝ} (hc : Continuous c) :
    Varies (fun z => c z • G z) :=
  fun {_} _ {_} {_} h k => (hc.comp h).mul (r h k)

theorem Varies.comp {A : Type} [TopologicalSpace A] (r : Varies G)
    {v : A → Z} (hv : Continuous v) : Varies (fun a => G (v a)) :=
  fun {_} _ {_} {_} h k => r (hv.comp h) k

theorem Varies.push_map (r : Varies G) {v : Z → X → Y}
    (hv : Continuous (Function.uncurry v)) : Varies (fun z => push (G z) (v z)) := by
  intro A _ a f ha hf
  exact r (f := fun i x => f i (v (a i) x)) ha
    (hf.comp (continuous_fst.prodMk (hv.comp ((ha.comp continuous_fst).prodMk continuous_snd))))

theorem Varies.pair (r : Varies G) (s : Varies H) :
    Varies (fun z => Selection.pair (G z) (H z)) := by
  intro A _ a f ha hf
  exact r (f := fun i x => H (a i) fun y => f i (x,y)) ha
    (s (f := fun ix : A × X => fun y => f ix.1 (ix.2,y)) (ha.comp continuous_fst)
      (hf.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))))

theorem varies_sum {I : Type*} {U : I → Z → Eval X} (s : Finset I)
    (h : ∀ i ∈ s, Varies (U i)) : Varies (fun z => ∑ i ∈ s, U i z) := by
  intro A _ a f ha hf
  simp only [Finset.sum_apply]
  exact continuous_finsetSum s fun i hi => h i hi ha hf

end
end Selection

