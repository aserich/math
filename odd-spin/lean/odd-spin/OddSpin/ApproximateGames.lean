module
public import OddSpin.EmbedExponents

@[expose] public section
open MeasureTheory Filter Topology
open OAI.DilutedSpinGlass OAI.DilutedSpinGlass.UniversalDictionary.Flexible
open scoped NNReal
namespace OddSpin.Link
noncomputable section
open OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement
open HeterogeneousMarks PhysicalRoot KernelTower PrescribedTree ConcreteReservoir
attribute [local instance] carrierMeasurable carrierBorel
open Layer OddSpin.Tree Kernel
open OAI.DilutedSpinGlass.UniversalDictionary


/-! # Both finite-game variables approximate any finite hierarchy

A menu uses one designated slot and fills the others by fields going
to +∞. At a fixed grid the calculation is exact up to a power of t.
Rounding the levels loses no tree with positive limiting probability.
-/

open Moment
variable {m : ℕ} {u : Fin m → ℝ}

lemma read_limit (s : ℕ → Record) (x : Record)
    (h : ∀ n : ℕ, 0<n → ∀ᵐ T ∂Tree.law n,
      Tendsto (fun j => (s j).read n T) atTop (𝓝 (x.read n T))) :
    Approaches (fun j => (s j).box) x.box := by
  intro i
  simp_rw [Record.distance]
  have hw := tendsto_integral_of_dominated_convergence (μ:=Tree.law (degree i))
    (F:=fun j T => |(s j).read (degree i) T - x.read (degree i) T|) (f:=fun _ => 0)
    (fun _ => 1+1)
    (fun j => ((((s j).test _).sub' (x.test _)).abs).meas.aestronglyMeasurable)
    (integrable_const _) (fun j => Eventually.of_forall fun T => by
      rw [Real.norm_eq_abs,abs_abs]
      exact (abs_sub _ _).trans (add_le_add ((s j).bd ..) (x.bd ..)))
  simp only [integral_zero] at hw
  refine hw ?_
  filter_upwards [h (degree i) (by unfold degree;omega)] with T ht
  simpa only [sub_self,abs_zero] using (ht.sub_const (x.read (degree i) T)).abs

def contraction (j : ℕ) := 1 - 1/(j+1:ℝ)

lemma contract (j : ℕ) : |contraction j| < 1 := by
  have hp : (0:ℝ) < 1/(j+1:ℝ) := by positivity
  have hh : 1/(j+1:ℝ) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; simp
  unfold contraction
  rw [abs_lt]; constructor <;> linarith

lemma contract_lim : Tendsto contraction atTop (𝓝 1) := by
  unfold contraction
  simpa only [sub_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_sub (1:ℝ)

lemma fill_initial {X : ℕ → Type*} (h : ∀ n, Nonempty (X n)) (m : ℕ) (u : ∀ j, X (j+m)) :
    ∃ v : ∀ j, X j, ∀ j, v (j+m) = u j := by
  refine ⟨fun n => if h' : m ≤ n then
    (Nat.sub_add_cancel h' : n-m+m=n) ▸ u (n-m) else (h n).some,fun j => ?_⟩
  simp only [dite_eq_left (Nat.le_add_left m j)]
  apply eq_of_heq
  have hu : ∀ a b, a = b → HEq (u a) (u b) := by rintro a _ rfl; rfl
  exact (eqRec_heq _ _).trans (hu _ _ (Nat.add_sub_cancel j m))

lemma shifted {x : Record} {s : ℕ → Record} (m : ℕ)
    (h : Approaches (fun n => (s (n+m)).box) x.box) :
    Approaches (fun n => (s n).box) x.box :=
  fun i => (tendsto_add_atTop_iff_nat m).mp (h i)

set_option maxHeartbeats 600000 in
lemma approximate_trial (x : Record) :
    ∃ W : ∀ L, Stationary.Trial L, Approaches (fun L => (row (W L)).box) x.box := by
  suffices hh : ∀ m (u : Fin m → ℝ) (hu : ordered (levels u)) (x : Mark (levels u)),
      ∃ W : ∀ L, Stationary.Trial L, Approaches (fun L => (row (W L)).box) (vec x) by
    obtain ⟨ms,ho,mk⟩ := x
    change ∃ W : ∀ L, Stationary.Trial L, Approaches (fun L => (row (W L)).box) (vec mk)
    have aux (t : List ℝ) (ht : ordered t) (v : Mark t) :
        ∃ W : ∀ L, Stationary.Trial L, Approaches (fun L => (row (W L)).box) (vec v) := by
      have h : ∀ (hw : ordered (levels t.get)) (v : Mark (levels t.get)),
          ∃ W : ∀ L, Stationary.Trial L, Approaches (fun L => (row (W L)).box) (vec v) := hh _ _
      rw [levels_eq,List.ofFn_get] at h
      exact h ht v
    exact aux _ ho mk
  intro m u hu x
  obtain ⟨W,hW⟩ := fill_initial (X:=Stationary.Trial)
    (fun L => ⟨outer 0 L (Layer.fixed false _)⟩) m
    (fun j => outer (contraction j) _ (snapped hu x j))
  refine ⟨W,shifted (s:=fun n => row (W n)) (x:=⟨_,hu,x⟩) m ?_⟩
  simp only [hW]
  refine read_limit _ _ fun n hn => ?_
  filter_upwards [snap_read hu x hn,good_ae n] with T ht hg
  have hh := (contract_lim.pow n).mul_const (moment x OneStep.sign n T)
  rw [one_pow,one_mul] at hh
  exact hh.congr' (ht.mono fun j hj => by dsimp only; rw [outer_read (contract j) _ _ hn hg,hj])



lemma approximate_menu (k : ℕ) (x : Record) :
    ∃ V : ∀ L, Menu L (k+1), Approaches (fun L => (path (V L)).box) x.box := by
  suffices hh : ∀ m (u : Fin m → ℝ) (hu : ordered (levels u)) (x : Mark (levels u)),
      ∃ V : ∀ L, Menu L (k+1), Approaches (fun L => (path (V L)).box) (vec x) by
    obtain ⟨ms,ho,mk⟩ := x
    have h : ∀ (hw : ordered (levels ms.get)) (v : Mark (levels ms.get)),
        ∃ V : ∀ L, Menu L (k+1), Approaches (fun L => (path (V L)).box) (vec v) := hh _ _
    rw [levels_eq,List.ofFn_get] at h
    exact h ho mk
  intro m u hu x
  obtain ⟨V,hV⟩ := fill_initial (X:=fun l => Menu l (k+1))
    (fun L => ⟨probe 0 k L (Layer.fixed false _)⟩) m
    (fun j => probe (contraction j) k _ (snapped hu x j))
  refine ⟨V,shifted (s:=fun n => path (V n)) (x:=⟨_,hu,x⟩) m ?_⟩
  simp only [hV]
  refine read_limit _ _ fun n hn => ?_
  filter_upwards [snap_read hu x hn,good_ae n] with T ht hg
  have hh := ((contract_lim.pow n).pow (k+1)).mul_const (moment x OneStep.sign n T)
  rw [one_pow,one_pow,one_mul] at hh
  exact hh.congr' (ht.mono fun j hj => by dsimp only; rw [probe_read (contract j) _ _ _ hn hg,hj])

end
end OddSpin.Link
