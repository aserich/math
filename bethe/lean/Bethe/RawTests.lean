module
public import Bethe.RawAmbient

@[expose] public section
namespace Bethe.Net
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c W : ℝ} {a b : Net c W} {i j k p : ℕ}


namespace Lens
variable (D : Lens W)

def eye (dir : Bool) (x y z : ℕ) := if dir then number (z,y,x) else number (x,y,z)

def ask (n d : ℕ) (A : Set ℕ) (dir : Bool) (T : Tree) (v : T.V) (p : ℕ) : ℝ :=
  if T.degree v ≤ d ∧ T.degree (T.move v p) ≤ d ∧
    eye dir (T.code (D.P n) n v) ((D.P n).mark (T.w v p)) (T.code (D.P n) n (T.move v p)) ∈ A
    then 1 else 0

def scan (n d : ℕ) (A : Set ℕ) (dir : Bool) (T : Tree) := T.star (D.ask n d A dir T)

variable (n d : ℕ) (A : Set ℕ) (dir : Bool)

theorem mask (T : Tree) (p : ℕ) : Measurable fun v => D.ask n d A dir T v p := by
  let f (z : ℕ × ℕ × ℕ × ℕ × ℕ) : ℝ :=
    if z.1 ≤ d ∧ z.2.1 ≤ d ∧ eye dir z.2.2.1 z.2.2.2.1 z.2.2.2.2 ∈ A then 1 else 0
  exact meas_discrete f (T.mdegree.prodMk ((T.mdegree.comp (T.mm p)).prodMk
    ((T.mcode (D.P n) n).prodMk (((D.P n).meas.comp (T.mw p)).prodMk
      ((T.mcode (D.P n) n).comp (T.mm p))))))

theorem scan_bound (T : Tree) (v : T.V) : |D.scan n d A dir T v| ≤ d := by
  by_cases h : T.degree v ≤ d
  · have hh (p : ℕ) (_ : p ∈ T.ports v) : |D.ask n d A dir T v p| ≤ 1 := by
      unfold ask;split <;> simp
    exact (T.star_bound hh).trans (by simpa using h)
  simp [scan,Tree.star,ask,h]

theorem scan_int (T : Tree) :
    (∫ v, D.scan n d A false T v ∂T.μ) = ∫ v, D.scan n d A true T v ∂T.μ := by
  have hh (v : T.V) (p : ℕ) (_ : p ∈ T.ports v) : 0 ≤ D.ask n d A false T v p := by
    unfold ask;split <;> simp
  refine (T.transport_pos _ (D.mask n d A false T) hh).trans ?_
  refine integral_congr_ae (Eventually.of_forall fun v => Tree.star_eq (T:=T) fun p hp => ?_)
  simp only [Tree.flip,ask,eye,T.reverse _ _ hp,T.same _ _ hp,Bool.false_eq_true,
    ite_false,ite_true,and_left_comm]

theorem scan_code {T S : Tree} {v : T.V} {u : S.V}
    (h : T.code (D.P n) (n+1) v = S.code (D.P n) (n+1) u) :
    D.scan n d A dir T v = D.scan n d A dir S u := by
  refine Tree.star_match h fun i _ j _ hw he => ?_
  unfold ask
  rw [(Tree.code_base h).2,(Tree.code_base he).2,(Tree.code_step.mp h).1,hw,he]

theorem scan_limit (L : Law c W) {μ : Measure (Root c W)} {U : ℕ → Tree}
    (h : reads μ U (D.P n)) :
    Tendsto (fun m => ∫ v, D.scan n d A dir (U m) v ∂(U m).μ) atTop
      (𝓝 (∫ s, D.scan n d A dir L.tree (point s) ∂μ)) := by
  obtain ⟨f,hf,he⟩ := Tree.represent (P:=D.P n) (r:=n+1) (fun _ => True) d (by positivity)
    (fun T _ => D.scan n d A dir T) (fun T _ => D.scan_bound n d A dir T)
    (fun _ _ _ _ _ _ e => D.scan_code n d A dir e)
  have hi (s : Root c W) : D.scan n d A dir L.tree (point s) = f (s.1.code (D.P n) (n+1) s.2) :=
    (he L.tree trivial _).trans (congrArg f (L.code_eq _ _ _ _ _).symm)
  simp_rw [hi]
  refine (h _ _ f hf).congr' (Eventually.of_forall fun m => ?_)
  exact integral_congr_ae (Eventually.of_forall fun _ => (he _ trivial _).symm)

end Lens
end
end Bethe.Net
