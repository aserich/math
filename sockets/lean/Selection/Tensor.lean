module
public import Selection.Batch

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {E F : Eval X} {d : ℕ} {D : Fin d → Eval X} {g : (Fin d → X) → ℝ}

structure Mean (E : Eval X) : Prop extends Regular E where
  pos : Supports E Set.univ
  unit : mass E = 1

theorem av_mean {S : Type} [Fintype S] (μ : Trial S) : Mean (av μ) :=
  ⟨av_reg μ,av_support μ,mass_av μ⟩

theorem point_mean (x : X) : Mean (point x) :=
  ⟨point_reg _,point_support trivial,rfl⟩

theorem Mean.const (r : Mean E) (x : ℝ) : E (fun _ => x) = x := by
  rw [r.toRules.const,r.unit,mul_one]

theorem Mean.mono (r : Mean E) {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, f x ≤ g x) : E f ≤ E g :=
  Supports.le r.pos r.toRules hf hg fun x _ => h x

theorem Mean.bound (r : Mean E) {f : X → ℝ} (hf : Continuous f) {c : ℝ}
    (h : ∀ x, |f x| ≤ c) : |E f| ≤ c := by
  simpa only [r.unit,mul_one] using Supports.bound r.pos r.toRules hf (fun x _ => h x)

theorem Mean.pair (r : Mean E) {G : Eval Y} (s : Mean G) : Mean (Selection.pair E G) :=
  ⟨r.toRegular.pair s.toRegular,Supports.mono (Supports.pair r.pos s.pos s.toRules)
    (Set.subset_univ _),by rw [mass_pair r.toRules,r.unit,s.unit,one_mul]⟩

theorem Mean.map (r : Mean E) {v : X → Y} (h : Continuous v) : Mean (push E v) :=
  ⟨r.push_map h,Supports.push_map r.pos h (fun _ _ => trivial),r.unit⟩

theorem Mean.iid (r : Mean E) (d : ℕ) : Mean (batch E d) :=
  ⟨r.batch_reg d,Supports.mono (Supports.batch_s r.pos r.toRegular d)
    (Set.subset_univ _),by rw [mass_batch r.toRules,r.unit,one_pow]⟩

def tensor {X : Type} : {d : ℕ} → (Fin d → Eval X) → Eval (Fin d → X)
  | 0, _, g => g Fin.elim0
  | _+1, D, g => D 0 fun x => tensor (Fin.tail D) fun xs => g (Fin.cons x xs)

omit [TopologicalSpace X] in
theorem tensor_same (E : Eval X) (d : ℕ) : tensor (fun _ : Fin d => E) = batch E d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    funext g
    rw [tensor,batch]
    change E (fun x => tensor (fun _ : Fin d => E) (fun xs => g (Fin.cons x xs))) = _
    rw [ih]

theorem tensor_mean (h : ∀ i, Mean (D i)) : Mean (tensor D) := by
  induction d with
  | zero => exact point_mean (Fin.elim0)
  | succ d ih =>
    have hh := ih (D := Fin.tail D) (fun i => h i.succ)
    exact ((h 0).pair hh).map (consWord_ct d)

/-- Replace one of the independent draws by a fresh draw. -/
theorem tensor_update (h : ∀ i, Mean (D i)) (r : Mean E) (hg : Continuous g)
    (j : Fin d) : tensor (Function.update D j E) g =
      tensor D (fun u => E fun x => g (Function.update u j x)) := by
  induction d with
  | zero => exact j.elim0
  | succ d ih =>
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [tensor,Function.update_self,Fin.tail_update_zero,Fin.update_cons_zero]
      have ht := tensor_mean (D := Fin.tail D) fun i => h i.succ
      rw [(h 0).const]
      exact r.flip ht.toRegular (f := fun x xs => g (Fin.cons x xs)) (hg.comp (consWord_ct _))
    simp only [tensor,Function.update_of_ne (Fin.succ_ne_zero i).symm,Fin.tail_update_succ,
      ← Fin.cons_update]
    apply congrArg (D 0)
    funext x
    exact ih (D := Fin.tail D) (g := fun xs => g (Fin.cons x xs)) (fun l => h l.succ)
      (hg.comp ((consWord_ct d).comp (continuous_const.prodMk continuous_id))) i

theorem tensor_resample (h : ∀ i, Mean (D i)) (hg : Continuous g) (j : Fin d) :
    tensor D (fun u => D j fun x => g (Function.update u j x)) = tensor D g := by
  rw [← tensor_update h (h j) hg,Function.update_eq_self]

theorem Mean.resample (r : Mean E) (hg : Continuous g) (j : Fin d) :
    batch E d (fun u => E fun x => g (Function.update u j x)) = batch E d g := by
  simpa only [tensor_same] using tensor_resample (D := fun _ => E) (fun _ => r) hg j

theorem Rules.refresh_ct (r : Rules E) (hg : Continuous g) (j : Fin d) :
    Continuous fun u => E fun x => g (Function.update u j x) :=
  r.vary (f := fun u x => g (Function.update u j x)) (hg.comp (continuous_update j))

end
end Selection

