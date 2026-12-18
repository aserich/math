module
public import Extremes.Table

@[expose] public section
namespace Selection.Extremes
open Real MeasureTheory Finset Filter Topology
noncomputable section

variable {k : ℕ} {a b θ t : ℝ} {μ ν : Trial Bool}


variable {S : Finset (Fin k)} {B : Finset (Finset (Fin k))}
  {X : Type} [TopologicalSpace X] {D : Fin k → Eval X}
  {w : Fin k → X → ℝ}

def Ternary (x : ℝ) : Prop := x = 0 ∨ |x| = 1

theorem ternary_prod {I : Type} {v : I → ℝ} (h : ∀ i, Ternary (v i)) (s : Finset I) :
    Ternary (∏ i ∈ s, v i) := by
  classical
  by_cases e : ∃ i ∈ s, v i = 0
  · obtain ⟨i,hi,he⟩ := e
    exact Or.inl (prod_eq_zero hi he)
  right
  rw [abs_prod]
  exact prod_eq_one fun i hi => (h i).resolve_left (fun h => e ⟨i,hi,h⟩)

theorem tensor_on (h : ∀ i, Mean (D i)) {U : Fin k → Set X} (s : ∀ i, Supports (D i) (U i)) :
    Supports (tensor D) {u | ∀ i, u i ∈ U i} := by
  induction k with
  | zero =>
    intro f _ hf
    exact hf _ (fun i => i.elim0)
  | succ k ih =>
    intro f hc hf
    have r := tensor_mean (D := Fin.tail D) (fun i => h i.succ)
    have ht : Supports (tensor (Fin.tail D)) {u | ∀ i, u i ∈ U i.succ} :=
      ih (D:=Fin.tail D) (U:=Fin.tail U) (fun i => h i.succ) (fun i => s i.succ)
    have c := hc.comp (consWord_ct k)
    apply s 0 (f := fun x => tensor (Fin.tail D) fun w => f (Fin.cons x w))
      (r.vary (f:=fun x w => f (Fin.cons x w)) c)
    intro x hx
    apply ht (hc.comp ((consWord_ct k).comp (continuous_const.prodMk continuous_id)))
    intro w hw
    apply hf
    intro i
    exact Fin.cases (by simpa [consWord] using hx) (fun j => by simpa [consWord] using (hw j : w j ∈ U j.succ)) i

def bitInfo (θ : ℝ) := (phi (1+θ) + phi (1-θ))/2
def tilt (θ : ℝ) := (phi (1+θ) - phi (1-θ))/2

theorem phi_ternary (θ : ℝ) (e : Ternary a) :
    phi (1+θ*a) = bitInfo θ * |a| + tilt θ * a := by
  rcases e with h|h
  · simp [h,phi]
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp h with rfl|rfl
  · rw [mul_one,abs_one,bitInfo,tilt]
    ring
  · rw [abs_neg,abs_one,mul_neg_one,← sub_eq_add_neg,bitInfo,tilt]
    ring

theorem mean_signed (h : ∀ i, Mean (D i)) (hc : ∀ i, Continuous (w i))
    (hm : ∀ i, D i (w i) = 0) (hs : S.Nonempty) :
    tensor D (fun u => ∏ i ∈ S, w i (u i)) = 0 := by
  rw [many_eval h hc]
  obtain ⟨i,hi⟩ := hs
  exact prod_eq_zero hi (hm i)

theorem check_unit (h : ∀ i, Mean (D i)) (hc : ∀ i, Continuous (w i))
    (hm : ∀ i, D i (w i) = 0) (hs : S.Nonempty) (θ : ℝ) :
    tensor D (check θ w S) = 1 := by
  rw [check_mean h hc]
  obtain ⟨i,hi⟩ := hs
  rw [prod_eq_zero hi (hm i),mul_zero,add_zero]


theorem phi_mean (h : ∀ i, Mean (D i)) (hc : ∀ i, Continuous (w i))
    (hm : ∀ i, D i (w i) = 0)
    (ht : ∀ i, Supports (D i) {x | Ternary (w i x)})
    (hs : S.Nonempty) (θ : ℝ) :
    tensor D (fun q => phi (check θ w S q)) =
    bitInfo θ * ∏ i ∈ S, D i (fun x => |w i x|) := by
  let m := tensor_mean h
  let F (u : Fin k → X) := ∏ i ∈ S, w i (u i)
  have c : Continuous F := many_ct hc S
  have a : ∀ i, Continuous ((fun i x => |w i x|) i) := fun i => (hc i).abs
  have cg : Continuous (fun u : Fin k → X => bitInfo θ * |F u| + tilt θ * F u) :=
    (continuous_const.mul c.abs).add (continuous_const.mul c)
  calc
    _ = tensor D (fun u => bitInfo θ * |F u| + tilt θ * F u) :=
      Supports.eq (tensor_on h ht) m.toRules (phi_ct.comp (check_ct θ hc S)) cg
      (fun u hu => phi_ternary θ (ternary_prod (v := fun i => w i (u i)) (fun i => hu i) S))
    _ = _ := by
      erw [m.add (continuous_const.mul c.abs) (continuous_const.mul c),
        m.left _ c.abs,m.left _ c]
      simp only [F,abs_prod,mean_signed h hc hm hs,mul_zero,add_zero]
      exact congrArg (bitInfo θ * ·) (many_eval h a S)

theorem table_phi (h : ∀ i, Mean (D i)) (hc : ∀ i, Continuous (w i))
    (hm : ∀ i, D i (w i) = 0) (ht : ∀ i, Supports (D i) {x | Ternary (w i x)})
    (hd : Apart B) (hs : ∀ S ∈ B, S.Nonempty) (θ : ℝ) :
    tensor D (fun u => phi (∏ S ∈ B, check θ w S u)) =
    bitInfo θ * ∑ S ∈ B, ∏ i ∈ S, D i (fun x => |w i x|) := by
  rw [groups_phi h hd (fun S _ => check_ct θ hc S) (fun S _ => check_reads θ w S)
    (fun S e => check_unit h hc hm (hs S e) θ),Finset.mul_sum]
  exact sum_congr rfl fun S e => phi_mean h hc hm ht (hs S e) θ
end
end Selection.Extremes
