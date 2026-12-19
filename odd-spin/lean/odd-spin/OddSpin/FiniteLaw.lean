module

public import OddSpin.Kernel

@[expose] public section

open Filter Topology
namespace OddSpin.Kernel

noncomputable section

/-!
Finite probability laws, independent products and exponential tilts.
All positive weights are allowed. Zero-weight atoms are discarded.
-/
structure Law (X : Type) where
  n : ℕ
  positive : 0 < n
  w : Fin n → ℝ
  pos : ∀ i, 0 < w i
  total : ∑ i, w i = 1
  val : Fin n → X

namespace Law

variable {X Y Z : Type}

def avg (μ : Law X) (f : X → ℝ) : ℝ := ∑ i, μ.w i * f (μ.val i)

@[simp] theorem const (μ : Law X) (c : ℝ) :
    μ.avg (fun _ => c) = c := by simp [avg, ← Finset.sum_mul, μ.total]

theorem congr (μ : Law X) {f g : X → ℝ} (h : ∀ i, f (μ.val i) = g (μ.val i)) :
    μ.avg f = μ.avg g := by
  apply Finset.sum_congr rfl
  intro i _
  rw [h]

theorem add (μ : Law X) (f g : X → ℝ) :
    μ.avg (fun x => f x + g x) = μ.avg f + μ.avg g := by
  simp [avg,mul_add,Finset.sum_add_distrib]

theorem sub (μ : Law X) (f g : X → ℝ) :
    μ.avg (fun x => f x - g x) = μ.avg f - μ.avg g := by
  simp [avg,mul_sub,Finset.sum_sub_distrib]

theorem scale (μ : Law X) (c : ℝ) (f : X → ℝ) :
    μ.avg (fun x => c*f x) = c*μ.avg f := by
  simp only [avg,Finset.mul_sum,mul_left_comm]

theorem strictly (μ : Law X) {f g : X → ℝ} (h : ∀ i, f (μ.val i) < g (μ.val i)) :
    μ.avg f < μ.avg g := by
  have hn : (Finset.univ : Finset (Fin μ.n)).Nonempty :=
    ⟨⟨0,μ.positive⟩, Finset.mem_univ _⟩
  exact Finset.sum_lt_sum_of_nonempty hn fun i _ => mul_lt_mul_of_pos_left (h i) (μ.pos i)

theorem inside (μ : Law X) {f : X → ℝ} (hf : ∀ x, |f x| < 1) :
    |μ.avg f| < 1 := by
  have hu := μ.strictly (f := f) (g := fun _ => 1) fun _ => (abs_lt.mp (hf _)).2
  have hl := μ.strictly (f := fun _ => -1) (g := f) fun _ => (abs_lt.mp (hf _)).1
  rw [const] at hu hl
  exact abs_lt.mpr ⟨hl,hu⟩

theorem positive_avg (μ : Law X) {f : X → ℝ} (hf : ∀ x, 0 < f x) :
    0 < μ.avg f := by
  simpa only [const] using μ.strictly (f := fun _ => 0) (g := f) (fun _ => hf _)

def raw (μ : Law X) (ν : Law Y) (f : X → Y → Z) : Law Z where
  n := μ.n*ν.n
  positive := Nat.mul_pos μ.positive ν.positive
  w := fun i =>
    μ.w ((finProdFinEquiv (m := μ.n) (n := ν.n)).symm i).1 *
      ν.w ((finProdFinEquiv (m := μ.n) (n := ν.n)).symm i).2
  pos := fun _ => mul_pos (μ.pos _) (ν.pos _)
  total := by
    let e : Fin μ.n × Fin ν.n ≃ Fin (μ.n*ν.n) := finProdFinEquiv
    rw [← Equiv.sum_comp e]
    simp only [e,Equiv.symm_apply_apply,Fintype.sum_prod_type,← Finset.mul_sum, ν.total,
        mul_one, μ.total]
  val := fun i =>
    f (μ.val ((finProdFinEquiv (m := μ.n) (n := ν.n)).symm i).1)
      (ν.val ((finProdFinEquiv (m := μ.n) (n := ν.n)).symm i).2)

theorem raw_avg (μ : Law X) (ν : Law Y) (f : X → Y → Z) (g : Z → ℝ) :
    (μ.raw ν f).avg g = μ.avg (fun x => ν.avg (fun y => g (f x y))) := by
  let e : Fin μ.n × Fin ν.n ≃ Fin (μ.n*ν.n) := finProdFinEquiv
  unfold raw
  simp only [avg]
  rw [← Equiv.sum_comp e]
  simp only [e,Equiv.symm_apply_apply,Fintype.sum_prod_type,Finset.mul_sum,mul_assoc]

/-- Canonical representatives make equality of finitely supported
    integration functionals sufficient for equality of laws. -/
def representative (f : (X → ℝ) → ℝ) (h : ∃ μ : Law X, μ.avg = f) : Law X :=
  Classical.choose h

def canon (μ : Law X) : Law X := representative μ.avg ⟨μ,rfl⟩

theorem canon_avg_fun (μ : Law X) : μ.canon.avg = μ.avg :=
  Classical.choose_spec (show ∃ ν : Law X, ν.avg = μ.avg from ⟨μ,rfl⟩)

@[simp] theorem canon_avg (μ : Law X) (f : X → ℝ) : μ.canon.avg f = μ.avg f :=
  congrFun μ.canon_avg_fun f

theorem canon_eq {μ ν : Law X} (h : ∀ f, μ.avg f = ν.avg f) : μ.canon = ν.canon := by
  unfold canon
  congr 1
  exact funext h

@[simp] theorem canon_canon (μ : Law X) : μ.canon.canon = μ.canon :=
  canon_eq μ.canon_avg

theorem eq {μ ν : Law X} (hμ : μ.canon = μ) (hν : ν.canon = ν)
    (h : ∀ f, μ.avg f = ν.avg f) : μ = ν := by rw [← hμ, ← hν, canon_eq h]

def point (x : X) : Law X :=
  canon ⟨1, Nat.one_pos, fun _ => 1, fun _ => zero_lt_one, by simp, fun _ => x⟩

@[simp] theorem point_avg (x : X) (f : X → ℝ) : (point x).avg f = f x := by
  rw [point,canon_avg]
  simp [avg]

def map (f : X → Y) (μ : Law X) : Law Y :=
  canon ⟨μ.n, μ.positive, μ.w, μ.pos, μ.total, f ∘ μ.val⟩

@[simp] theorem map_avg (μ : Law X) (f : X → Y) (g : Y → ℝ) :
    (μ.map f).avg g = μ.avg (fun x => g (f x)) := by
  rw [map,canon_avg]
  rfl

theorem swap (μ : Law X) (ν : Law Y) (f : X → Y → ℝ) :
    μ.avg (fun x => ν.avg (f x)) = ν.avg (fun y => μ.avg (fun x => f x y)) := by
  simp only [avg,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

def bind₂ (μ : Law X) (ν : Law Y) (f : X → Y → Z) := (μ.raw ν f).canon

@[simp] theorem bind₂_avg (μ : Law X) (ν : Law Y) (f : X → Y → Z) (g : Z → ℝ) :
    (μ.bind₂ ν f).avg g = μ.avg (fun x => ν.avg (fun y => g (f x y))) := by
  rw [bind₂,canon_avg,raw_avg]

@[simp] theorem canon_bind₂ (μ : Law X) (ν : Law Y) (f : X → Y → Z) :
    (μ.bind₂ ν f).canon = μ.bind₂ ν f := canon_canon _

@[simp] theorem canon_point (x : X) : (point x).canon = point x := canon_canon _

@[simp] theorem canon_map (μ : Law X) (f : X → Y) : (μ.map f).canon = μ.map f := canon_canon _

def tilt (μ : Law X) (f : X → ℝ) (hf : ∀ x, 0 < f x) : Law X where
  n := μ.n
  positive := μ.positive
  w := fun i => μ.w i * f (μ.val i)/μ.avg f
  pos := fun _ => div_pos (mul_pos (μ.pos _) (hf _)) (μ.positive_avg hf)
  total := by rw [← Finset.sum_div]; exact div_self (μ.positive_avg hf).ne'
  val := μ.val

theorem tilt_avg (μ : Law X) (f : X → ℝ) (hf : ∀ x, 0 < f x) (g : X → ℝ) :
    (μ.tilt f hf).avg g = μ.avg (fun x => f x * g x) / μ.avg f := by
  simp only [avg,tilt, Finset.sum_div, div_mul_eq_mul_div, mul_assoc]
  rfl

theorem tilt_product (μ ν : Law X) (f : X → ℝ) (hf : ∀ x, 0 < f x) (g : X → X → ℝ) :
    (μ.tilt f hf).avg (fun x => (ν.tilt f hf).avg (fun y => g x y)) =
     μ.avg (fun x => ν.avg (fun y => f x*f y*g x y))/(μ.avg f * ν.avg f) := by
  simp_rw [tilt_avg]
  rw [← div_div]
  simp only [avg,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  simp only [mul_assoc]
  simp only [Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  ring

end Law

theorem Represented.avg {X Y : Type} {K : X → X → ℝ} (h : Represented K)
    (μ : Y → Law X) :
    Represented (fun y z => (μ y).avg (fun x => (μ z).avg (fun v => K x v))) := by
  obtain ⟨I,φ,hφ⟩ := h
  refine ⟨I, fun y i => (μ y).avg (fun x => φ x i),?_⟩
  intro y z
  simp only [Law.avg,Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply hasSum_sum
  intro i _
  apply hasSum_sum
  intro j _
  refine (((hφ ((μ y).val i) ((μ z).val j)).mul_left ((μ z).w j)).mul_left
    ((μ y).w i)).congr_fun ?_
  intro k
  ring

end
end OddSpin.Kernel
