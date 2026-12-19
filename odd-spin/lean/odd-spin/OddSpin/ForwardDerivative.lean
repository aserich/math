module
public import OddSpin.FirstVariation

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # The derivative of a tilted tree moment -/

variable {X : Type} {ms : List ℝ} {n : ℕ} {u m t : ℝ} {S A : Team} {T : Shape}
  {V : ℝ → X → ℝ} {v : X → ℝ} {F : ℝ → ℕ → X → ℝ} {g : ℕ → X → ℝ}

def speed (x : Tower X (m::ms)) (n : ℕ) (T : Shape) (A : Team)
    (f g : ℕ → X → ℝ) (v : X → ℝ) :=
  (kids x).avg (fun y => velocity y n T m A f g v + m * mean y v * test y T A f)
    - m * mean x v * branch x T f A

lemma velocity_rec (x : Tower X (m::ms)) (h : Valid n T)
    (hu : 0 ≤ u) (hle : u ≤ m) (hm : Allowed (m::ms)) (hs : group n T u S)
    (f g : ℕ → X → ℝ) (v : X → ℝ) :
    velocity x n T u S f g v =
      ∑ A ∈ parts T m S, rest x T S f A * speed x n T A f g v := by
  have he (A : Team) (ha : A ∈ parts T m S) :
      rest x T S f A * speed x n T A f g v =
        rest x T S f A * (kids x).avg (fun y => bulk y T A f g) -
        rest x T S f A * (kids x).avg (fun y => extra y n T m A f v) -
        m * mean x v * test x T S f := by
    have he' (y : Tower X ms) : velocity y n T m A f g v + m * mean y v * test y T A f =
        bulk y T A f g - extra y n T m A f v := by unfold velocity; ring
    simp only [speed,he',Law.sub,test_split x f ha]
    ring
  rw [velocity,bulk_rule x f g h hm.head (group_sub hs),extra_rule x f v h hu hle hm hs,
    Finset.sum_congr rfl he,Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_const,
    nsmul_eq_mul]
  ring

lemma speedD (x : Tower X (m::ms)) (T : Shape) (A : Team) (n : ℕ)
    (hv : ∀ z, HasDerivAt (fun s => V s z) (v z) t)
    (hi : ∀ y : Tower X ms, HasDerivAt (fun s => test (changed y (V s)) T A (F s))
      (velocity (changed y (V t)) n T m A (F t) g v) t) :
    HasDerivAt (fun s => branch (changed x (V s)) T (F s) A)
      (speed (changed x (V t)) n T A (F t) g v) t := by
  simp only [speed,changed,mean,kids_node,branch,Law.map_avg]
  exact weightedD (kids x) m
    (V:=fun s y => score y (V s)) (v:=fun y => mean (changed y (V t)) v)
    (F:=fun s y => test (changed y (V s)) T A (F s))
    (f:=fun y => velocity (changed y (V t)) n T m A (F t) g v)
    (fun y => scoreD y hv) hi

theorem testD (x : Tower X ms) (h : Good n T)
    (hu : 0 ≤ u) (hm : Levels u ms) (hs : group n T u S)
    (hv : ∀ z, HasDerivAt (fun s => V s z) (v z) t)
    (hf : ∀ i z, HasDerivAt (fun s => F s i z) (g i z) t) :
    HasDerivAt (fun s => test (changed x (V s)) T S (F s))
      (velocity (changed x (V t)) n T u S (F t)
        (fun i z => g i z + v z * F t i z) v) t := by
  induction ms generalizing u S with
  | nil =>
    change u = 1 at hm
    subst u
    obtain ⟨i,hi⟩ := single_top h hs
    rw [leaf_vel _ h hs _ _ _ i hi]
    simpa only [hi,test,changed,Finset.prod_singleton] using hf i (atom x)
  | cons m ms ih =>
    rw [velocity_rec _ h.toValid hu hm.1 hm.ok hs]
    have hd := HasDerivAt.fun_finsetProd
      (f:=fun A s => branch (changed x (V s)) T (F s) A)
      (f':=fun A => speed (changed x (V t)) n T A (F t)
        (fun i z => g i z + v z * F t i z) v)
      (u:=parts T m S) (fun A ha => speedD x T A n hv
        (fun y => ih y (hu.trans hm.1) hm.2 (child_group h.toValid hs hm.1 ha)))
    simp only [smul_eq_mul] at hd
    exact hd


end
end OddSpin.Layer
