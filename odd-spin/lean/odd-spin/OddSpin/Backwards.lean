module
public import OddSpin.Thermal

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Exact insertion at all levels
The input exponents may include a quenched zero. The terminal
exponent 1 is appended explicitly when taking the posterior. -/
variable {ms : List ℝ} {t m : ℝ}

abbrev Trial (ms : List ℝ) := Spin (ms ++ [1])

def price : (ms : List ℝ) → Hier ms → ℝ
  | [], w => Real.log (Kernel.mass w)
  | m::ms, P => free (X:=Hier ms) P m (price ms)

lemma price_eq (hm : ordered ms) : price ms = val ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    ext x
    rw [price,free,ite_eq_right hm.1.ne',ih hm.2.2]
    rfl

def post : (ms : List ℝ) → Hier ms → Trial ms
  | [], w => thermal w
  | m::ms, P => node m ((weighted (X:=Hier ms) P m (price ms)).map (post ms))

def encode (h : |t| < 1) : (ms : List ℝ) → Trial ms → Hier ms
  | [], x => field h x
  | _::ms, x => (kids x).map (encode h ms)

lemma encode_flip (h : |t| < 1) (ms : List ℝ) (x : Trial ms) :
    encode (t:=-t) (by rwa [abs_neg]) ms x = Kernel.flip ms (encode h ms x) := by
  induction ms with
  | nil => simp only [encode,field,Kernel.flip,neg_mul,sub_eq_add_neg]; ring_nf
  | cons u ms ih =>
    rw [encode,encode,flip_node]
    apply Law.eq (by simp) (by simp)
    intro f; simp only [Law.map_avg,ih]

lemma encode_cost (h : |t| < 1) (ms : List ℝ) (x : Hier ms) (y : Trial ms) :
    price ms (fuse ms x (encode h ms y)) = price ms x +
      score (joint (post ms x) y) (increment spinCoupling t) := by
  induction ms with
  | nil => exact thermal_cost h x y
  | cons u ms ih =>
    let P : Law (Hier ms) := x
    let Q := kids (ms:=ms++[1]) y
    have eq : fuse (u::ms) x (encode h (u::ms) y) =
        P.bind₂ Q (fun a b => fuse ms a (encode h ms b)) := by
      rw [encode,fuse_node]
      apply Law.eq (by simp) (by simp)
      intro f
      simp only [Law.bind₂_avg,Law.map_avg]; rfl
    rw [eq,price,price]
    exact iter_free P Q (post ms) (fun a b => fuse ms a (encode h ms b))
      (price ms) (price ms) (fun r b => score (joint r b) (increment spinCoupling t)) ih u

lemma encode_post (h : |t| < 1) (ms : List ℝ) (x : Hier ms) (y : Trial ms) :
    post ms (fuse ms x (encode h ms y)) =
    replace Prod.fst (changed (joint (post ms x) y) (increment spinCoupling t)) := by
  induction ms with
  | nil => exact thermal_post h x y
  | cons u ms ih =>
    let P : Law (Hier ms) := x
    let Q := kids (ms:=ms++[1]) y
    have eq : fuse (u::ms) x (encode h (u::ms) y) =
        P.bind₂ Q (fun a b => fuse ms a (encode h ms b)) := by
      rw [encode,fuse_node]
      apply Law.eq (by simp) (by simp)
      intro f
      simp only [Law.bind₂_avg,Law.map_avg]; rfl
    rw [eq,post]
    change _ = replace Prod.fst (changed (ms:=u::(ms++[1])) _ _)
    rw [changed,replace,kids_node]
    refine congrArg (node (X:=Bool) (ms:=ms++[1]) u) ?_
    refine Law.eq ?_ ?_ ?_
    · exact Law.canon_map ..
    · exact Law.canon_map ..
    intro f
    rw [Law.map_avg,Law.map_avg,Law.map_avg]
    exact iter_weight P Q (post ms) (fun a b => fuse ms a (encode h ms b))
      (price ms) (price ms) (fun r b => score (joint r b) (increment spinCoupling t))
      (encode_cost h ms) u (fun a => f (post ms a))
      (fun r b => f (replace Prod.fst (changed (joint r b) (increment spinCoupling t))))
      (fun a b => congrArg f (ih a b))


end
end OddSpin.Layer
