module
public import OddSpin.BorelEdge

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Literal
noncomputable section
open OddSpin.Tree OddSpin.OneStep OddSpin.Layer Set


/-! # Independent children on an atomic hierarchy
The product of incoming factors is formed before applying the power
mean. Splitting one coordinate at a time identifies this calculation
with integration against the product of the directing laws. -/
open Kernel
variable {n : ℕ} {a m : ℝ} {ms : List ℝ}

def signedField (ha : Tiny a) (e : Bool) (x : Layer.Trial ms) :=
  Layer.encode (t:=a*sign e) (by rw [abs_mul,abs_sign,mul_one];exact ha.abs) ms x

def row (ha : Tiny a) (ms : List ℝ) :
    {n : ℕ} → (Fin n → Bool) → (Fin n → Layer.Trial ms) → Hier ms
  | 0,_,_ => Kernel.unit ms
  | _+1,e,x => fuse ms (signedField ha (e 0) (x 0))
      (row ha ms (fun i => e i.succ) (fun i => x i.succ))

def readRow (x : Fin n → Layer.Trial ms) : Fin n → Spins ms := fun i => injectMark (x i)

set_option maxHeartbeats 600000 in
lemma split_average (ha : Tiny a) (e : Fin n → Bool)
    (x : Fin n → Layer.Trial (m::ms)) (g : Hier ms → ℝ)
    {f : (Fin n → Spins ms) → ℝ} (hc : Continuous f)
    (h : ∀ z, g (row ha ms e z) = f (readRow z)) :
    Law.avg (X:=Hier ms) (row ha (m::ms) e x) g =
      ∫ w, f w ∂(vectorLaw (readRow x)).toMeasure := by
  induction n generalizing g with
  | zero =>
    rw [row,Kernel.unit,Law.point_avg]
    have he : f = fun _ => g (Kernel.unit ms) := funext fun v => by
      have ht := h Fin.elim0
      rw [row] at ht
      rw [ht,Subsingleton.elim v (readRow Fin.elim0)]
    rw [he,integral_const];simp
  | succ n ih =>
    let z : Layer.Spin (m::(ms++[1])) := x 0
    let ys (i : Fin n) := x i.succ
    let ν (i : Fin n) := (unroll (readRow ys i)).toMeasure
    let μ := atoms (injectMark (ms:=ms++[1])) (Layer.kids z)
    have hm : (vectorLaw (readRow x)).toMeasure = Measure.pi (push μ.toMeasure ν) := by
      change Measure.pi (fun i => (unroll (readRow x i)).toMeasure) = _
      apply congrArg Measure.pi
      funext i;cases i using Fin.cases <;> simp only [push_head,push_tail] <;> rfl
    rw [hm,int_head μ.toMeasure ν hc, atoms_avg]
    rw [row,fuse,Law.bind₂_avg]
    change Law.avg (Law.map (signedField ha (e 0) (ms:=ms)) (Layer.kids z)) _ = _
    rw [Law.map_avg]
    apply congrArg (Law.avg (Layer.kids z))
    funext w
    refine ih (fun i => e i.succ) ys (fun y => g (fuse ms (signedField ha (e 0) w) y))
      (f:=fun v => f (push (injectMark w) v)) (by fun_prop) ?_
    intro r
    have hh := h (push w r)
    rw [row] at hh
    simp only [push_head,push_tail] at hh
    rw [hh]
    congr 1
    funext i;cases i using Fin.cases <;> simp [readRow]



def costAt (a : ℝ) (e : Fin n → Bool) (x : Fin n → ℝ) :=
  Real.log (valueAt a fun i => sign (e i) * x i)

lemma costAt_cont (ha : Tiny a) (e : Fin n → Bool) :
    Continuous (narrow (costAt a e)) := by
  unfold narrow costAt
  refine Continuous.log (by unfold valueAt;fun_prop) ?_
  intro v
  apply ne_of_gt
  refine (lower_pos n).trans_le (site_bound (small_fan ha (m:=1/2) (by constructor <;> norm_num)) ?_).1
  intro i
  rw [abs_mul,abs_sign,one_mul]
  exact abs_le.mpr (v i).prop

lemma row_nil (ha : Tiny a) (e : Fin n → Bool) (x : Fin n → Layer.Trial []) :
    let w : Weight := row ha [] e x
    w.up = ∏ i, (1+a*(sign (e i)*pol (x i))) ∧
    w.dn = ∏ i, (1-a*(sign (e i)*pol (x i))) := by
  induction n with
  | zero => simp [row,Kernel.unit]
  | succ n ih =>
    obtain ⟨hu,hd⟩ := ih (fun i => e i.succ) (fun i => x i.succ)
    simp only [row,fuse,signedField,Layer.encode,field,hu,hd,Fin.prod_univ_succ,mul_assoc]
    simp

lemma price_row (ha : Tiny a) (e : Fin n → Bool) (x : Fin n → Layer.Trial ms) :
    price ms (row ha ms e x) = quoteN (narrow (costAt a e)) ms (readRow x) := by
  induction ms with
  | nil =>
    obtain ⟨hu,hd⟩ := row_nil ha e x
    simp only [price,quoteN,Kernel.mass,narrow,costAt,readRow,mag,polar_atomic,valueAt,hu,hd]
  | cons m ms ih =>
    rw [price,quoteN,free,bill,Layer.norm]
    split
    · exact split_average ha e x _ (quote_cont (costAt_cont ha e) ms) ih
    · rw [split_average ha e x _ (f:=fun v => Real.exp (m*quoteN (narrow (costAt a e)) ms v))
        (by have := quote_cont (costAt_cont ha e) ms;fun_prop) (by intro z;rw [ih])]

end
end OddSpin.Literal
