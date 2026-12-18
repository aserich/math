module
public import Selection.Entropy

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S Q T I : Type} [Fintype S] [Fintype Q] [Fintype T] [Fintype I] [DecidableEq I]
  {p q : Dist S} {k : ℕ} {u : Fin k → Dist Q} {μ : Trial Q} {W : (Fin k → Q) → ℝ}
  {v : S → ℝ} {a s t b : ℝ} {L : Rate S}

/-- Information between the two coordinates of a finite joint distribution. -/
def pairInformation (r : Dist (S × T)) := entropy (r.image Prod.fst) + entropy (r.image Prod.snd) - entropy r

theorem pairInformation_nonneg (r : Dist (S × T)) : 0 ≤ pairInformation r := by
  let a := r.image Prod.fst
  let b := r.image Prod.snd
  have hp (x : S × T) (h : r x ≠ 0) : a x.1 ≠ 0 := image_support r Prod.fst x h
  have hq (x : S × T) (h : r x ≠ 0) : b x.2 ≠ 0 := image_support r Prod.snd x h
  have h := entropy_le (p := r) (q := a.prod b) (fun x hx => mul_ne_zero (hp x hx) (hq x hx))
  have hg : r.E (fun x => log (a.prod b x)) =
      r.E (fun x => log (a x.1) + log (b x.2)) :=
    E_on_support _ (fun x hx => log_mul (hp x hx) (hq x hx))
  rw [hg,r.add] at h
  change 0 ≤ (-a.E (fun x => log (a x))) + (-b.E (fun x => log (b x))) - entropy r
  rw [show a.E (fun x => log (a x)) = _ from r.image_E Prod.fst (fun x => log (a x)),
    show b.E (fun x => log (b x)) = _ from r.image_E Prod.snd (fun x => log (b x))]
  linarith

variable (p : Dist S) (r : Dist T) (w : S × T → ℝ)

def detailA (r : Dist T) (w : S × T → ℝ) (x : S) := r.E fun y => w (x,y)
def detailB (p : Dist S) (w : S × T → ℝ) (y : T) := p.E fun x => w (x,y)
def mixedDetail :=
  (p.prod r).E (fun z => phi (w z)) - p.E (fun x => phi (detailA r w x)) -
    r.E (fun y => phi (detailB p w y)) + phi ((p.prod r).E w)

/-- Independent details become dependent after observation. This is the
    exact gain of the interaction, pointwise in the coarse information and
    the output mark. Likelihoods need not be normalized or strictly positive. -/
theorem conditional_identity (h : 0 ≤ w) :
    mixedDetail p r w = (p.prod r).E w * pairInformation (tilted (p.prod r) w) := by
  let m := (p.prod r).E w
  let q := tilted (p.prod r) w
  have hj (f) : m * q.E f = (p.prod r).E (fun z => w z * f z) := tilted_E _ h f
  have ha (f) : m * (q.image Prod.fst).E f = p.E (fun x => detailA r w x * f x) := by
    rw [q.image_E,hj,Dist.prod_E]; simp only [Dist.right,detailA]
  have hb (f) : m * (q.image Prod.snd).E f = r.E (fun y => detailB p w y * f y) := by
    rw [q.image_E,hj,Dist.prod_E,Dist.swap p r (fun x y => w (x,y) * f y)]
    simp only [Dist.right,detailB]
  have hc : (p.prod r).E (fun z => w z * log (p.prod r z)) =
      p.E (fun x => detailA r w x * log (p x)) + r.E (fun y => detailB p w y * log (r y)) := by
    rw [← ha (fun x => log (p x)),← hb (fun y => log (r y)),q.image_E,q.image_E,
      ← mul_add,← q.add,hj]
    exact E_on_support _ fun z hz => congrArg (w z * ·) (log_mul
      (left_ne_zero_of_mul hz) (right_ne_zero_of_mul hz))
  have H := entropy_balance hj
  rw [hc] at H
  unfold mixedDetail pairInformation
  change _ - _ - _ + phi m = m * (entropy (q.image Prod.fst) + entropy (q.image Prod.snd) - entropy q)
  linarith [entropy_balance ha,entropy_balance hb]

theorem mixedDetail_nonneg (h : 0 ≤ w) : 0 ≤ mixedDetail p r w := by
  rw [conditional_identity _ _ _ h]
  exact mul_nonneg ((p.prod r).nonneg h) (pairInformation_nonneg _)

/-- A finite stochastic kernel. The left side is I(Y;A,B)-I(Y;A)-I(Y;B)
    written by output. The right side is I(A;B|Y). -/
theorem joint_information (K : S × T → Dist Q) :
    let v := fun y z => K z y
    (∑ y, mixedDetail p r (v y)) =
      ∑ y, (p.prod r).E (v y) * pairInformation (tilted (p.prod r) (v y)) :=
  sum_congr rfl fun y _ => conditional_identity _ _ _ (fun z => (K z).nn y)

end
end Selection

