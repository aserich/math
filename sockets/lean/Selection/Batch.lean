module
public import Selection.Pair

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {E E' : Eval X} {F : Eval Y} {S : Set X} {T : Set Y}

def consWord (d : ℕ) (x : X × (Fin d → X)) : Fin (d+1) → X := Fin.cons x.1 x.2

theorem consWord_ct (d : ℕ) : Continuous (consWord (X := X) d) := by
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [consWord, Fin.cons_zero] using
      (continuous_fst : Continuous fun p : X × (Fin d → X) => p.1)
  · simpa only [consWord, Fin.cons_succ, Function.comp_def] using
      ((continuous_apply j).comp (continuous_snd (X := X) (Y := Fin d → X)))

omit [TopologicalSpace X] in
theorem batch_next (E : Eval X) (d : ℕ) :
    batch E (d+1) = push (pair E (batch E d)) (consWord d) := rfl

theorem Regular.batch_reg (r : Regular E) (d : ℕ) : Regular (batch E d) := by
  induction d with
  | zero => exact point_reg (Fin.elim0)
  | succ d ih => exact (r.pair ih).push_map (consWord_ct d)

theorem Varies.batch_v {G : Z → Eval X} (r : Varies G) (d : ℕ) :
    Varies fun z => batch (G z) d := by
  induction d with
  | zero => exact (point_reg (Fin.elim0 : Fin 0 → X)).fixed
  | succ d ih =>
    intro A _ a f ha hf
    exact Varies.push_map (G := fun z => Selection.pair (G z) (batch (G z) d))
      (Varies.pair (G := G) (H := fun z => batch (G z) d) @r @ih)
      (v := fun _ => consWord d) ((consWord_ct d).comp continuous_snd) ha hf

theorem Supports.batch_s (p : Supports E S) (r : Regular E) (d : ℕ) :
    Supports (batch E d) {u | ∀ j, u j ∈ S} := by
  induction d with
  | zero => exact point_support (x := Fin.elim0) (fun i => Fin.elim0 i)
  | succ d ih =>
    rw [batch_next]
    apply Supports.push_map (p.pair @ih (r.batch_reg d).toRules) (consWord_ct d)
    intro x hx i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [consWord,Fin.cons_zero] using hx.1
    · simpa only [consWord,Fin.cons_succ] using hx.2 j

theorem mass_batch (r : Rules E) (d : ℕ) : mass (batch E d) = mass E ^ d := by
  induction d with
  | zero => rw [pow_zero]; rfl
  | succ d ih => rw [batch_next, mass_push, mass_pair r, ih, pow_succ']

theorem Regular.batch_const (r : Regular E) (d : ℕ) (c : ℝ) :
    batch E d (fun _ => c) = c * mass E ^ d := by
  rw [(r.batch_reg d).const,mass_batch r.toRules]

theorem batch_prod {d : ℕ} (r : Regular E) {g : Fin d → X → ℝ}
    (hg : ∀ j, Continuous (g j)) :
    batch E d (fun u => ∏ i, g i (u i)) = ∏ i, E (g i) := by
  induction d with
  | zero => simp [batch]
  | succ d ih =>
    rw [batch,Fin.prod_univ_succ]
    simp only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
    have hc : Continuous (fun xs : Fin d → X => ∏ i, g i.succ (xs i)) :=
      continuous_finsetProd _ fun i _ => (hg _).comp (continuous_apply _)
    simp only [(r.batch_reg d).left _ hc, ih (g := fun j => g j.succ) (fun _ => hg _)]
    exact r.right _ (hg 0)

theorem batch_pow (r : Regular E) {g : X → ℝ} (hg : Continuous g) (d : ℕ) :
    batch E d (fun u => ∏ i, g (u i)) = E g ^ d := by
  simpa using batch_prod (d := d) r (g := fun _ => g) (fun _ => hg)

omit [TopologicalSpace X] in
theorem batch_point (x : X) (d : ℕ) (f : (Fin d → X) → ℝ) :
    batch (point x) d f = f (fun _ => x) := by
  induction d with
  | zero => exact congrArg f (funext fun i => i.elim0)
  | succ d ih =>
    rw [batch,point,ih]
    exact congrArg f (funext fun i => by
      refine Fin.cases ?_ (fun j => ?_) i <;> simp)

omit [TopologicalSpace X] [TopologicalSpace Y] in
theorem batch_push (v : X → Y) (E : Eval X) (d : ℕ) (f : (Fin d → Y) → ℝ) :
    batch (push E v) d f = batch E d (fun u => f (v ∘ u)) := by
  induction d with
  | zero => exact congrArg f (funext fun i => i.elim0)
  | succ d ih =>
    rw [batch,batch]
    apply congrArg E
    funext x
    dsimp only
    rw [ih]
    apply congrArg (batch E d)
    funext xs
    exact congrArg f (funext fun i => by
      refine Fin.cases ?_ (fun j => ?_) i <;> simp)

end
end Selection

