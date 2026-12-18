module
public import Bethe.IndexedArms

@[expose] public section
namespace Bethe.Net.Bond
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c W : ℝ} {a b : Net c W} {i j k p : ℕ}

variable {l m : List ℕ} {d : Option ℕ} {z : Hue}


theorem measurable_card {A : Type} [MeasurableSpace A] {q : A → ℕ → Prop}
    (hm : ∀ i, MeasurableSet {v | q v i}) :
    Measurable fun v => (ENat.card {i // q v i} : ℝ≥0∞) := by
  let f (i : ℕ) (v : A) := if q v i then (1:ℝ≥0∞) else 0
  have he (v : A) : (ENat.card {i // q v i} : ℝ≥0∞) = ∑' i, f i v := by
    rw [← ENNReal.tsum_one]
    refine (_root_.tsum_subtype {i | q v i} (fun _ => (1:ℝ≥0∞))).trans ?_
    exact tsum_congr fun i => by by_cases h : q v i <;> simp [h,f,Set.indicator]
  simp_rw [he]
  exact Measurable.tsum (fun i => Measurable.ite (hm i) measurable_const measurable_const)

theorem measurable_infinite {A : Type} [MeasurableSpace A] {q : A → ℕ → Prop}
    (hm : ∀ i, MeasurableSet {v | q v i}) :
    MeasurableSet {v | Infinite {i // q v i}} := by
  simpa only [ENat.toENNReal_eq_top,ENat.card_eq_top] using
    (measurableSet_eq_fun (measurable_card hm) (measurable_const (a:=(∞:ℝ≥0∞))))

theorem mthrough (i j k : ℕ) : MeasurableSet {a : Net c W | Through a i j k} := by
  simp only [Through,Set.ofPred_exists]
  exact MeasurableSet.iUnion fun l => (mpath i none (j::l)).inter (ms_const ((j::l).getLastD i = k))

theorem marms (i : ℕ) : Measurable fun a : Net c W => arms a i :=
  meas_filter (mnear i) fun j => measurable_infinite (mthrough i j)

theorem mover (i : ℕ) : Measurable fun a : Net c W => over a i :=
  ((meas_discrete (fun s : Finset ℕ => (s.card:ℝ)) (marms i)).sub measurable_const).max
    measurable_const

def sample (v : Exp c W) : Root c W := (trim v.1.1 v.2,v.1.2)
theorem msample : Measurable (sample (c:=c) (W:=W)) :=
  (mtrim.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk measurable_fst.snd

abbrev SiteSet (r : Root c W) := {j // r.1.Reach r.2 j}
abbrev Cluster (v : Exp c W) := SiteSet (sample v)
def volume (r : Root c W) := (ENat.card (SiteSet r) : ℝ≥0∞)
def extra (r : Root c W) := over r.1 r.2
def size : Exp c W → ℝ≥0∞ := volume ∘ sample
def excess : Exp c W → ℝ := extra ∘ sample
def inverse (v : Exp c W) := (size v).toReal⁻¹

theorem mvolume : Measurable (volume (c:=c) (W:=W)) :=
  measurable_from_prod_countable_left fun i => measurable_card (mreach i)

theorem mextra : Measurable (extra (c:=c) (W:=W)) :=
  measurable_from_prod_countable_left mover

theorem msize : Measurable (size (c:=c) (W:=W)) := mvolume.comp msample

theorem mexcess : Measurable (excess (c:=c) (W:=W)) := mextra.comp msample

theorem minverse : Measurable (inverse (c:=c) (W:=W)) := msize.ennreal_toReal.inv

@[simp] theorem size_top (v : Exp c W) : size v = ∞ ↔ Infinite (Cluster v) := by
  change (ENat.card (Cluster v):ℝ≥0∞) = ∞ ↔ _
  rw [ENat.toENNReal_eq_top,ENat.card_eq_top]

theorem mpercolates : MeasurableSet {v : Exp c W | Infinite (Cluster v)} := by
  simpa only [size_top] using measurableSet_eq_fun (msize (c:=c) (W:=W))
    (measurable_const (a:=(∞:ℝ≥0∞)))

end
end Bethe.Net.Bond
