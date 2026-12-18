module
public import Selection.Hard

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

structure BTest {X : Type} [TopologicalSpace X] (f : X → ℝ) : Prop where
  ct : Continuous f
  bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f x| ≤ C

section
variable {X : Type} [TopologicalSpace X] {f g : X → ℝ}

theorem bt_const (c : ℝ) : BTest (fun _ : X => c) :=
  ⟨continuous_const,|c|,abs_nonneg _,fun _ => le_rfl⟩

theorem BTest.sub (h : BTest f) (j : BTest g) : BTest fun x => f x - g x := by
  obtain ⟨C,hC,hc⟩ := h.bounded
  obtain ⟨D,hD,hd⟩ := j.bounded
  exact ⟨h.ct.sub j.ct,C+D,add_nonneg hC hD,fun x =>
    (abs_sub _ _).trans (add_le_add (hc x) (hd x))⟩

theorem BTest.add (h : BTest f) (j : BTest g) : BTest fun x => f x + g x := by
  obtain ⟨C,hC,hc⟩ := h.bounded
  obtain ⟨D,hD,hd⟩ := j.bounded
  exact ⟨h.ct.add j.ct,C+D,add_nonneg hC hD,fun x =>
    (abs_add_le _ _).trans (add_le_add (hc x) (hd x))⟩

theorem BTest.mul (h : BTest f) (j : BTest g) : BTest fun x => f x * g x := by
  obtain ⟨C,hC,hc⟩ := h.bounded
  obtain ⟨D,hD,hd⟩ := j.bounded
  refine ⟨h.ct.mul j.ct,C*D,mul_nonneg hC hD,fun x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hc x) (hd x) (abs_nonneg _) hC

theorem BTest.sq (h : BTest f) : BTest fun x => f x ^ 2 := by
  simpa only [pow_two] using h.mul h

theorem BTest.abs (h : BTest f) : BTest fun x => |f x| := by
  obtain ⟨C,hC,hc⟩ := h.bounded
  exact ⟨h.ct.abs,C,hC,fun x => (abs_abs _).trans_le (hc x)⟩

theorem BTest.comp {Y : Type} [TopologicalSpace Y] {v : Y → X}
    (h : BTest f) (hv : Continuous v) : BTest fun y => f (v y) := by
  obtain ⟨C,hC,hc⟩ := h.bounded
  exact ⟨h.ct.comp hv,C,hC,fun y => hc (v y)⟩
end

variable {S : Type} {u v : S → ℝ} {L K : Rate S} {a b c : ℝ} {f g : (S → ℝ) → ℝ}

def raw (L : Rate S) (f : (S → ℝ) → ℝ) (u : S → ℝ) :=
  exp (-mass L) * evolve L f u

theorem observe_raw (L : Rate S) (f : (S → ℝ) → ℝ) (u : S → ℝ) :
    observe L f u = raw L f (u * drift L) := rfl

theorem raw_translated (L : Rate S) (f : (S → ℝ) → ℝ) (u v : S → ℝ) :
    raw L f (u * v) = raw L (fun w => f (w * v)) u := by
  rw [raw,raw,evolve_translated]

theorem Regular.raw_left (r : Regular L) (hf : Continuous f) (x : ℝ) (u : S → ℝ) :
    raw L (fun v => x * f v) u = x * raw L f u := by
  rw [raw,raw,r.evolve_left hf,mul_left_comm]

theorem Regular.raw_const (r : Regular L) (u : S → ℝ) (c : ℝ) :
    raw L (fun _ => c) u = c := by
  rw [raw,evolve]
  have h : (∑' n, series L (fun _ => c) u n) = c * exp (mass L) := by
    rw [← (exp_series (mass L)).tsum_eq,← tsum_mul_left]
    exact tsum_congr fun n => by rw [series,steps,r.batch_const,mul_div_assoc]
  rw [h,mul_left_comm,← exp_add,neg_add_cancel,exp_zero,mul_one]

@[simp] theorem raw_zero (f : (S → ℝ) → ℝ) (u : S → ℝ) : raw 0 f u = f u := by
  simp [raw]

variable [Fintype S]

theorem BTest.growth (h : BTest f) : Growth f := by
  obtain ⟨C,hC,hc⟩ := h.bounded
  exact ⟨h.ct,C,hC,fun {_} hU {_} _ => (hc _).trans
    (le_mul_of_one_le_right hC (one_le_pow₀ hU))⟩

theorem Valid.raw_growth (r : Valid L b) (hf : Growth f) : Growth (raw L f) :=
  (r.evolve_growth hf).left _

theorem Valid.raw_rate (r : Valid L b) (s : Valid K a) (hf : Growth f) (u : S → ℝ) :
    raw (L+K) f u = raw L (raw K f) u := by
  change _ = exp (-mass L) * evolve L (fun u => exp (-mass K) * evolve K f u) u
  rw [raw,mass_add,neg_add,exp_add,mul_assoc,r.evolve_add_rate s hf,
    r.evolve_left (s.evolve_ct hf)]

theorem Valid.raw_add (r : Valid L b) (hf : Growth f) (hg : Growth g) (u : S → ℝ) :
    raw L (fun v => f v + g v) u = raw L f u + raw L g u := by
  rw [raw,raw,raw,r.evolve_add hf hg,mul_add]

theorem Valid.raw_sub (r : Valid L b) (hf : Growth f) (hg : Growth g) (u : S → ℝ) :
    raw L (fun v => f v - g v) u = raw L f u - raw L g u := by
  simpa only [neg_one_mul,sub_eq_add_neg] using (r.raw_add hf (hg.left (-1)) u).trans
    (congrArg (raw L f u + ·) (r.raw_left hg.ct _ _))

theorem Valid.raw_le (r : Valid L b) (hf : Growth f) (hg : Growth g)
    (hu : 0 ≤ u) (h : ∀ v, 0 ≤ v → f v ≤ g v) :
    raw L f u ≤ raw L g u :=
  mul_le_mul_of_nonneg_left (r.evolve_le hf hg hu h) (exp_pos _).le

theorem Valid.raw_bound (r : Valid L b) (hf : Growth f) (u : S → ℝ) {C : ℝ}
    (h : ∀ v, 0 ≤ v → |f (v * u)| ≤ C) : |raw L f u| ≤ C := by
  have he : raw L f u = raw L (fun v => f (v * u)) 1 := by
    rw [← raw_translated,one_mul]
  rw [he]
  refine abs_le.mpr ⟨?_,?_⟩
  · rw [← r.raw_const 1 (-C)]
    exact r.raw_le (growth_const _) (hf.translated u) zero_le_one fun v hv =>
      (abs_le.mp (h v hv)).1
  rw [← r.raw_const 1 C]
  exact r.raw_le (hf.translated u) (growth_const _) zero_le_one fun v hv =>
    (abs_le.mp (h v hv)).2

theorem BTest.raw_test (hf : BTest f) (r : Valid L b) : BTest (raw L f) := by
  obtain ⟨C,hC,hc⟩ := hf.bounded
  exact ⟨(r.raw_growth hf.growth).ct,C,hC,fun u => r.raw_bound hf.growth u fun _ _ => hc _⟩

end
end Selection

