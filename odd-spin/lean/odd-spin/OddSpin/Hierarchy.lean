module

public import OddSpin.FiniteLaw

@[expose] public section

open Filter Topology
namespace OddSpin.Kernel

noncomputable section

/-!
Recursion for the ratio of joined and separate hierarchical partition
functions. The second spin weight has its signs reversed once and for
all, so the bottom ratio is 1-uv.
-/

structure Weight where
  up : ℝ
  dn : ℝ
  pos_up : 0 < up
  pos_dn : 0 < dn

def spinMean (w : Weight) := (w.up-w.dn)/(w.up+w.dn)
def mass (w : Weight) := (w.up+w.dn)/2

def crossed (x y : Weight) : Weight :=
  ⟨x.up*y.dn, x.dn*y.up, mul_pos x.pos_up y.pos_dn, mul_pos x.pos_dn y.pos_up⟩

theorem mass_pos (w : Weight) : 0 < mass w := half_pos (add_pos w.pos_up w.pos_dn)

theorem spin_interior (w : Weight) : |spinMean w| < 1 := by
  have hp := add_pos w.pos_up w.pos_dn
  rw [spinMean, abs_div, abs_of_pos hp, div_lt_iff₀ hp,one_mul, abs_lt]
  constructor <;> linarith [w.pos_up, w.pos_dn]

theorem spin_identity (x y : Weight) :
    mass (crossed x y)/(mass x * mass y) = 1 - spinMean x * spinMean y := by
  have hx := add_pos x.pos_up x.pos_dn
  have hy := add_pos y.pos_up y.pos_dn
  unfold mass crossed spinMean
  dsimp only
  field_simp
  ring

@[reducible] def Hier : List ℝ → Type
  | [] => Weight
  | _::ms => Law (Hier ms)

def top : List ℝ → ℝ
  | [] => 1
  | m::_ => m

def ordered : List ℝ → Prop
  | [] => True
  | m::ms => 0 < m ∧ m ≤ top ms ∧ ordered ms

theorem top_pos {ms : List ℝ} (h : ordered ms) : 0 < top ms := by
  cases ms with
  | nil => exact zero_lt_one
  | cons _ _ => exact h.1

abbrev level (m : ℝ) (x : ℝ) := Real.exp (m*x)

def val : (ms : List ℝ) → Hier ms → ℝ
  | [], w => Real.log (mass w)
  | m::ms, μ =>
    Real.log (Law.avg (X := Hier ms) μ (fun x => level m (val ms x))) / m

def join : (ms : List ℝ) → Hier ms → Hier ms → Hier ms
  | [], x, y => crossed x y
  | _::ms, μ, ν => Law.bind₂ (X := Hier ms) (Y := Hier ms) μ ν (join ms)

def gap (ms : List ℝ) (x y : Hier ms) := val ms x + val ms y - val ms (join ms x y)
def kernel (ms : List ℝ) (q : ℝ) (x y : Hier ms) := 1 - Real.exp (-q*gap ms x y)

def tilted (ms : List ℝ) (m : ℝ) (μ : Law (Hier ms)) :=
  μ.tilt (fun x => level m (val ms x)) (fun _ => Real.exp_pos _)

theorem nil_kernel (q : ℝ) (x y : Weight) :
    kernel [] q x y = 1-(1-spinMean x*spinMean y)^q := by
  rw [← spin_identity, Real.rpow_def_of_pos
    (div_pos (mass_pos _) (mul_pos (mass_pos x) (mass_pos y))),
    Real.log_div (mass_pos _).ne' (mul_pos (mass_pos x) (mass_pos y)).ne',
    Real.log_mul (mass_pos x).ne' (mass_pos y).ne']
  change 1 - Real.exp (-q*(Real.log (mass x) + Real.log (mass y) -
      Real.log (mass (crossed x y)))) = _
  congr 2
  ring

theorem level_mean {m : ℝ} (hm : 0 < m) (ms : List ℝ) (μ : Law (Hier ms)) :
    Real.exp (m*val (m::ms) μ) = μ.avg (fun x => level m (val ms x)) := by
  change Real.exp (m*(Real.log (μ.avg (fun x => level m (val ms x)))/m)) = _
  rw [mul_div_cancel₀ _ hm.ne',Real.exp_log (μ.positive_avg (f := fun x => level m (val ms x)) (fun _ => Real.exp_pos _))]

theorem exp_ratio {m : ℝ} (ms : List ℝ) (x y : Hier ms) :
    Real.exp (-m*gap ms x y) =
      Real.exp (m*val ms (join ms x y))/(Real.exp (m*val ms x) * Real.exp (m*val ms y)) := by
  rw [← Real.exp_add, ← Real.exp_sub]
  unfold gap
  congr 1
  ring

theorem node_ratio {m : ℝ} (hm : 0 < m) (ms : List ℝ) (μ ν : Law (Hier ms)) :
    Real.exp (-m*gap (m::ms) μ ν) =
    (tilted ms m μ).avg (fun x => (tilted ms m ν).avg (fun y => Real.exp (-m*gap ms x y))) := by
  rw [exp_ratio (m:=m) (m::ms) μ ν, level_mean hm ms μ, level_mean hm ms ν]
  change Real.exp (m*val (m::ms) (μ.bind₂ ν (join ms))) / _ = _
  rw [level_mean hm, Law.bind₂_avg, tilted, tilted, Law.tilt_product μ ν (fun x => level m (val ms x))
    (fun _ => Real.exp_pos _) (fun x y => Real.exp (-m*gap ms x y))]
  apply congrArg (fun z => z / _)
  apply Law.congr
  intro i
  apply Law.congr
  intro j
  rw [exp_ratio]
  unfold level
  rw [mul_div_cancel₀ _ (mul_pos (Real.exp_pos _) (Real.exp_pos _)).ne']

def subkernel (ms : List ℝ) (m : ℝ) (μ ν : Law (Hier ms)) :=
  (tilted ms m μ).avg (fun x => (tilted ms m ν).avg (fun y => kernel ms m x y))

theorem node_kernel {m : ℝ} (hm : 0 < m) (ms : List ℝ) (μ ν : Law (Hier ms)) (q : ℝ) :
    kernel (m::ms) q μ ν = 1-(1-subkernel ms m μ ν)^(q/m) := by
  have he : subkernel ms m μ ν = 1 - Real.exp (-m*gap (m::ms) μ ν) := by
    rw [node_ratio hm ms μ ν]
    simp only [subkernel,kernel, Law.sub,Law.const]
  rw [he, sub_sub_cancel,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
  unfold kernel
  congr 2
  field_simp

end
end OddSpin.Kernel
