module
public import OddSpin.Backwards

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # The independent sign is sampled only at the outermost level -/

open OneStep
variable {ms : List ℝ} {a : ℝ} {k : ℕ} {T : Shape}

abbrev mesh (ms : List ℝ) := 0 :: (ms ++ [1])
abbrev Mark (ms : List ℝ) := Spin (mesh ms)

lemma levels_of_ordered (hm : ordered ms) : Levels 0 (mesh ms) := by
  suffices aux : ∀ r ≤ top ms, Levels r (ms ++ [1]) from
    ⟨le_rfl,aux _ (top_pos hm).le⟩
  induction ms with
  | nil => exact fun _ h => ⟨h,rfl⟩
  | cons m ms ih => exact fun _ h => ⟨h,ih hm.2.2 _ hm.2.1⟩

lemma Tiny.abs (ha : Tiny a) : |a|<1 := by rw [abs_of_pos ha.1]; linarith [ha.2]

def plus (ha : Tiny a) (y : Mark ms) : Roots ms := encode ha.abs (0::ms) y
def minus (ha : Tiny a) (y : Mark ms) : Roots ms :=
  encode (t:=-a) (by rw [abs_neg]; exact ha.abs) (0::ms) y

def packet (ha : Tiny a) (y : Mark ms) : Roots ms :=
  (coin 1 1 one_pos one_pos true false).bind₂ (kids (ms:=ms++[1]) y)
    fun b v => if b then encode ha.abs ms v else
      encode (t:=-a) (by rw [abs_neg]; exact ha.abs) ms v

lemma packet_avg (ha : Tiny a) (y : Mark ms) (f : Hier ms → ℝ) :
    (packet ha y).avg f = ((plus ha y).avg f + (minus ha y).avg f)/2 := by
  rw [packet,Law.bind₂_avg,coin_avg]
  simp only [plus,minus,encode,Law.map_avg,ite_true,Bool.false_eq_true,ite_false,one_mul]
  norm_num

lemma plus_minus (ha : Tiny a) (y : Mark ms) :
    minus ha y = Kernel.flip (0::ms) (plus ha y) := encode_flip ha.abs (0::ms) y

lemma minus_plus (ha : Tiny a) (y : Mark ms) :
    plus ha y = Kernel.flip (0::ms) (minus ha y) := by
  have h := encode_flip (t:=-a) (by rw [abs_neg]; exact ha.abs) (0::ms) y
  simp only [neg_neg] at h
  exact h

lemma packet_symm (ha : Tiny a) (y : Mark ms) : Kernel.Symmetric ms (packet ha y) := by
  intro f
  rw [packet_avg,packet_avg]
  have h := congrArg (fun P : Roots ms => P.avg f) (plus_minus ha y)
  have g := congrArg (fun P : Roots ms => P.avg f) (minus_plus ha y)
  simp only [flip_node,Law.map_avg] at g h
  rw [← g,← h,add_comm]

def posterior (x : Roots ms) : Mark ms := post (0::ms) x
def revenue (x : Roots ms) := x.avg (price ms)
abbrev extend (x y : Roots ms) : Roots ms := fuse (0::ms) x y

lemma moment_zero (x : Mark ms) (hk : 0<k) (h : Valid k T) :
    moment x sign k T =
      (kids (ms:=ms++[1]) x).avg (fun z => moment z sign k T) := by
  change moment (ms:=0::(ms++[1])) x sign k T = _
  rw [moment,test,parts_single (fun i _ j _ => h.nn i j) ⟨0,Finset.mem_range.mpr hk⟩,
    Finset.prod_singleton]
  rfl

lemma posterior_moment (x : Roots ms) (hk : 0<k) (h : Valid k T) :
    moment (posterior x) sign k T =
      x.avg (fun z => moment (post ms z) sign k T) := by
  rw [moment_zero _ hk h,posterior,post,kids_node,Law.map_avg,weighted_eq]
  simp [norm]

lemma revenue_add (ha : Tiny a) (x : Roots ms) (y : Mark ms) :
    revenue (extend x (packet ha y)) =
    revenue x + signedLog (joint (posterior x) y) spinCoupling a := by
  have hz {t : ℝ} (ht : |t|<1) :
      revenue (extend x (encode ht (0::ms) y)) =
      revenue x + score (joint (posterior x) y) (increment spinCoupling t) := by
    have he := encode_cost ht (0::ms) x y
    rw [price,price,free,free,ite_eq_left rfl,ite_eq_left rfl] at he
    exact he
  have he : revenue (extend x (packet ha y)) =
      (revenue (extend x (plus ha y)) + revenue (extend x (minus ha y)))/2 := by
    simp only [revenue,extend,fuse_node,Law.bind₂_avg,packet_avg,div_eq_inv_mul,Law.scale,Law.add]
  have hm : increment spinCoupling (-a) = increment (fun v => -spinCoupling v) a := by
    ext; simp [increment]
  rw [he,plus,minus,hz,hz,hm,signedLog]
  ring

lemma posterior_add (ha : Tiny a) (x : Roots ms) (y : Mark ms) (hk : 0<k) (h : Valid k T) :
    moment (posterior (extend x (packet ha y))) sign k T =
    moment (posterior x) sign k T + addMark (posterior x) sign y sign a k T := by
  have hz {t : ℝ} (ht : |t|<1) :
      moment (posterior (extend x (encode ht (0::ms) y))) sign k T =
      moment (changed (joint (posterior x) y) (increment spinCoupling t)) (fun z => sign z.1) k T := by
    rw [posterior,extend,encode_post ht (0::ms) x y]
    change moment (ms:=0::(ms++[1])) _ _ _ _ = _
    rw [moment,test_replace]
    rfl
  have he : moment (posterior (extend x (packet ha y))) sign k T =
      (moment (posterior (extend x (plus ha y))) sign k T +
       moment (posterior (extend x (minus ha y))) sign k T)/2 := by
    simp only [posterior_moment _ hk h,extend,fuse_node,Law.bind₂_avg,packet_avg,
      div_eq_inv_mul,Law.scale,Law.add]
  have hm : increment spinCoupling (-a) = increment (fun v => -spinCoupling v) a := by
    ext; simp [increment]
  rw [he,plus,minus,hz,hz,hm,addMark,add_sub_cancel,response]
  rfl


end
end OddSpin.Layer
