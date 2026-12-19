module

public import OddSpin.Lists

@[expose] public section

open Filter Topology
namespace OddSpin.Kernel

noncomputable section

open Join

theorem Law.mono {X : Type} (μ : Law X) {f g : X → ℝ}
    (h : ∀ i, f (μ.val i) ≤ g (μ.val i)) : μ.avg f ≤ μ.avg g :=
  Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (μ.pos i).le)

theorem Law.abs_bound {X : Type} (μ : Law X) {f : X → ℝ} {C : ℝ}
    (h : ∀ i, |f (μ.val i)| ≤ C) : |μ.avg f| ≤ C := by
  have hh := μ.mono (f := f) (g := fun _ => C) fun i => (abs_le.mp (h i)).2
  have hl := μ.mono (f := fun _ => -C) (g := f) fun i => (abs_le.mp (h i)).1
  rw [Law.const] at hh hl
  exact abs_le.mpr ⟨hl,hh⟩

/-- At each leaf, both Ising weights lie between exp(-C) and exp(C). -/
def bounded (C : ℝ) : (ms : List ℝ) → Hier ms → Prop
  | [], w => (Real.exp (-C) ≤ w.up ∧ w.up ≤ Real.exp C) ∧
             (Real.exp (-C) ≤ w.dn ∧ w.dn ≤ Real.exp C)
  | _::ms, μ => ∀ i, bounded C ms (Law.val (X := Hier ms) μ i)

theorem exp_bound {a b C m : ℝ} (hm : 0 < m) :
    |a-b| ≤ C ↔ (Real.exp (-m*C)*Real.exp (m*b) ≤ Real.exp (m*a) ∧
      Real.exp (m*a) ≤ Real.exp (m*C)*Real.exp (m*b)) := by
  rw [abs_le,← Real.exp_add,← Real.exp_add,Real.exp_le_exp,Real.exp_le_exp]
  constructor
  · intro h
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left h.1 hm.le,
      mul_le_mul_of_nonneg_left h.2 hm.le]
  · intro h
    constructor <;> apply le_of_mul_le_mul_left _ hm <;> linarith

theorem leaf_bound {w : Weight} {C : ℝ} (hb : bounded C [] w) (x : Weight) :
    |val [] (fuse [] x w) - val [] x| ≤ C := by
  change |Real.log (mass (fuse [] x w)) - Real.log (mass x)| ≤ C
  rw [exp_bound (m := 1) one_pos,one_mul,one_mul,one_mul,neg_mul,one_mul,
      Real.exp_log (mass_pos _),Real.exp_log (mass_pos _)]
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := hb
  simp only [mass, fuse]
  constructor <;> linarith [mul_le_mul_of_nonneg_left h₁ x.pos_up.le,
    mul_le_mul_of_nonneg_left h₂ x.pos_up.le, mul_le_mul_of_nonneg_left h₃ x.pos_dn.le,
    mul_le_mul_of_nonneg_left h₄ x.pos_dn.le]

theorem val_bound {ms : List ℝ} (ho : ordered ms) {C : ℝ} {y : Hier ms}
    (hb : bounded C ms y) (x : Hier ms) :
    |val ms (fuse ms x y) - val ms x| ≤ C := by
  induction ms with
  | nil => exact leaf_bound hb x
  | cons m ms ih =>
    obtain ⟨hm,_,hm'⟩ := ho
    change Law (Hier ms) at x y
    rw [exp_bound hm, fuse_node, level_mean hm, level_mean hm, Law.bind₂_avg]
    have h (i : Fin x.n) (j : Fin y.n) :=
      (exp_bound hm).mp (ih hm' (hb j) (x.val i))
    rw [← Law.scale,← Law.scale]
    constructor
    · apply Law.mono
      intro i
      rw [← Law.const y (Real.exp (-m*C)*level m (val ms (x.val i)))]
      exact Law.mono y (fun j => (h i j).1)
    · apply Law.mono
      intro i
      rw [← Law.const y (Real.exp (m*C)*level m (val ms (x.val i)))]
      exact Law.mono y (fun j => (h i j).2)

def supported (C : ℝ) (ms : List ℝ) (ν : Roots ms) := ∀ j, bounded C ms (ν.val j)

theorem avg_fuse_bound {ms : List ℝ} (ho : ordered ms) {C : ℝ} {ν : Roots ms}
    (hb : supported C ms ν) (μ : Roots ms) :
    |(μ.bind₂ ν (fuse ms)).avg (val ms) - μ.avg (val ms)| ≤ C := by
  rw [Law.bind₂_avg,← Law.sub]
  apply Law.abs_bound
  intro i
  rw [← Law.const ν (val ms (μ.val i)), ← Law.sub]
  exact ν.abs_bound fun j => val_bound ho (hb j) _

variable {ms : List ℝ} {C : ℝ} {μ ν : Roots ms}

theorem left_bound (ho : ordered ms) (hμ : supported C ms μ) (ν : Roots ms) (n : Counts) :
    |star ms μ ν (n+left) - star ms μ ν n| ≤ C := by
  unfold star lists
  rw [bundle_succ_left, fuse_node]
  exact avg_fuse_bound ho hμ _

theorem right_bound (ho : ordered ms) (μ : Roots ms) (hν : supported C ms ν) (n : Counts) :
    |star ms μ ν (n+right) - star ms μ ν n| ≤ C := by
  unfold star lists
  rw [bundle_succ_right, fuse_node]
  exact avg_fuse_bound ho hν _

theorem star_zero (ms : List ℝ) (μ ν : Roots ms) : star ms μ ν 0 = 0 := by
  unfold star lists
  rw [bundle_empty, unit_node, Law.point_avg, unit_val]

set_option maxHeartbeats 600000 in
theorem star_growth (ho : ordered ms) (hμ : supported C ms μ) (hν : supported C ms ν)
    (n : Counts) : |star ms μ ν n| ≤ C*size n := by
  let f := star ms μ ν
  have step {n e : Counts} (h : |f n| ≤ C*size n)
      (h' : |f (n+e)-f n| ≤ C) (he : size e = 1) : |f (n+e)| ≤ C*size (n+e) := by
    have hh := abs_add_le (f (n+e)-f n) (f n)
    rw [sub_add_cancel] at hh
    rw [size_add,he]
    linarith
  obtain ⟨a,b⟩ := n
  induction b with
  | zero =>
    induction a with
    | zero => change |star ms μ ν 0| ≤ C*size 0; simp [star_zero,size]
    | succ a ih =>
      exact step (n := (a,0)) (e := left) ih (left_bound ho hμ ν (a,0)) (by norm_num [size,left])
  | succ b ih =>
    exact step (n := (a,b)) (e := right) ih (right_bound ho μ hν (a,b)) (by norm_num [size,right])

theorem diff_bound (ho : ordered ms) (hμ : supported C ms μ) (hν : supported C ms ν)
    (n : Counts) : |diff (star ms μ ν) n| ≤ 2*C := by
  have h₁ := left_bound ho hμ ν n
  have h₂ := right_bound ho μ hν n
  rw [diff,abs_le]
  constructor <;> linarith [abs_le.mp h₁,abs_le.mp h₂]

theorem star_lists (ho : ordered ms) (hμ : supported C ms μ) (hν : supported C ms ν)
    (sμ : Symmetric ms μ) (sν : Symmetric ms ν) :
    Lists ms (star ms μ ν) (lists ms μ ν) C :=
  ⟨star_growth ho hμ hν,fun _ => rfl,star_two sμ sν⟩

open scoped NNReal in
/-- No joining, growth or insertion formula assumed. The only hypotheses
    are ordered exponents, bounded positive weights at every leaf and
    invariance of each root law under exchange of its two spin weights. -/
theorem poisson_concave (ho : ordered ms) (hμ : supported C ms μ) (hν : supported C ms ν)
    (sμ : Symmetric ms μ) (sν : Symmetric ms ν) (d : ℝ≥0) :
    ConcaveOn ℝ (Set.Icc (0:ℝ) 1) (site (star ms μ ν) d) :=
  (star_lists ho hμ hν sμ sν).concave ho d

open scoped NNReal in
theorem poisson_strict (ho : ordered ms) (hμ : supported C ms μ) (hν : supported C ms ν)
    (sμ : Symmetric ms μ) (sν : Symmetric ms ν) {d : ℝ≥0} (hd : 0 < (d:ℝ))
    (hs : diff (star ms μ ν) right < diff (star ms μ ν) left) :
    StrictConcaveOn ℝ (Set.Icc (0:ℝ) 1) (site (star ms μ ν) d) :=
  (star_lists ho hμ hν sμ sν).strict ho hd (diff_bound ho hμ hν) hs

end
end OddSpin.Kernel
