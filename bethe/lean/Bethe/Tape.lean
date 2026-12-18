module
public import Bethe.Address

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal


open Address
variable (T : Tree) {A : Type} [MeasurableSpace A] (ν : Measure A) [IsProbabilityMeasure ν]

def letter (v : T.V) (i : ℕ) : Letter := (i,T.back v i)
@[simp] theorem letter_fst (v : T.V) (i : ℕ) : (T.letter v i).1 = i := rfl
theorem letter_inj (v : T.V) : Function.Injective (T.letter v) := fun _ _ h => congrArg Prod.fst h
theorem letter_rev {v : T.V} {i : ℕ} (h : i ∈ T.ports v) :
    T.letter (T.move v i) (T.back v i) = (T.letter v i).swap := by
  simp [letter,T.twice _ _ h]
theorem mletter (i : ℕ) : Measurable fun v => T.letter v i :=
  measurable_const.prodMk (T.mr i)

def hop (x : T.V × Cloud A) (i : ℕ) : T.V × Cloud A :=
  (T.move x.1 i,shift (T.letter x.1 i) x.2)

theorem mhop (i : ℕ) : Measurable fun x : T.V × Cloud A => T.hop x i := by
  refine ((T.mm i).comp measurable_fst).prodMk (Measurable.of_eval (fun p => ?_))
  exact meas_select (f:=fun (x : T.V × Cloud A) a => x.2 (jump a p))
    (fun j => (measurable_pi_apply (jump j p)).comp measurable_snd)
    ((T.mletter i).comp measurable_fst)

omit [MeasurableSpace A] in
theorem hop_rev (x : T.V × Cloud A) {i : ℕ} (h : i ∈ T.ports x.1) :
    T.hop (T.hop x i) (T.back x.1 i) = x := by
  simp [hop,T.reverse _ _ h,T.letter_rev h]

theorem tape_sum (f : T.V × Cloud A → ℕ → ℝ≥0∞)
    (hf : ∀ i, Measurable (fun x => f x i)) :
    (∫⁻ x, ∑ i ∈ T.ports x.1, f x i ∂T.μ.prod (iid ν)) =
      ∫⁻ v, ∑ i ∈ T.ports v, ∫⁻ z, f (v,z) i ∂iid ν ∂T.μ := by
  rw [lintegral_prod _ (meas_sum (s:=fun x : T.V × Cloud A => T.ports x.1) (T.mp.comp measurable_fst) hf).aemeasurable]
  exact lintegral_congr fun v => lintegral_finsetSum (T.ports v) (f:=fun i z => f (v,z) i) fun i _ =>
    (hf i).comp (measurable_const.prodMk measurable_id)

theorem tape_balance (f : T.V × Cloud A → ℕ → ℝ≥0∞)
    (hf : ∀ i, Measurable (fun x => f x i)) :
    (∫⁻ x, ∑ i ∈ T.ports x.1, f x i ∂T.μ.prod (iid ν)) =
      ∫⁻ x, ∑ i ∈ T.ports x.1, f (T.hop x i) (T.back x.1 i) ∂T.μ.prod (iid ν) := by
  let g (x : T.V × Cloud A) (i : ℕ) := f (T.hop x i) (T.back x.1 i)
  have hg (i : ℕ) : Measurable fun x => g x i :=
    meas_select (f:=fun x j => f (T.hop x i) j) (fun j => (hf j).comp (T.mhop i))
      ((T.mr i).comp measurable_fst)
  rw [T.tape_sum ν f hf,T.tape_sum ν g hg]
  rw [T.balance (fun v i => ∫⁻ z, f (v,z) i ∂iid ν) (fun i => (hf i).lintegral_prod_right')]
  refine lintegral_congr fun v => sum_congr rfl fun i _ => Eq.symm ?_
  exact (shift_preserves ν (T.letter v i)).lintegral_comp
    (f:=fun z => f (T.move v i,z) (T.back v i))
    ((hf _).comp (measurable_const.prodMk measurable_id))

def tape : Tree where
  V := T.V × Cloud A
  μ := T.μ.prod (iid ν)
  ports x := T.ports x.1
  move := T.hop
  back x := T.back x.1
  b x := T.b x.1
  w x := T.w x.1
  mp := T.mp.comp measurable_fst
  mm := T.mhop
  mr i := (T.mr i).comp measurable_fst
  mb := T.mb.comp measurable_fst
  mw i := (T.mw i).comp measurable_fst
  hb x := T.hb x.1
  hw x := T.hw x.1
  incidence x := T.incidence x.1
  reverse x _ := T.hop_rev x
  twice x := T.twice x.1
  same x := T.same x.1
  balance := T.tape_balance ν

def read (x : T.V × Cloud A) (i : ℕ) : A := x.2 [T.letter x.1 i]

omit [MeasurableSpace A] in
theorem read_rev (x : T.V × Cloud A) {i : ℕ} (h : i ∈ T.ports x.1) :
    T.read (T.hop x i) (T.back x.1 i) = T.read x i := by
  simp [read,hop,shift,T.letter_rev h]

theorem mread (i : ℕ) : Measurable fun x : T.V × Cloud A => T.read x i :=
  meas_select (f:=fun (x : T.V × Cloud A) a => x.2 [a])
    (fun j => (measurable_pi_apply [j]).comp measurable_snd)
    ((T.mletter i).comp measurable_fst)

theorem tape_code (P : Paint) (r : ℕ) (x : T.V × Cloud A) :
    (T.tape ν).code P r x = T.code P r x.1 := by
  induction r generalizing x with
  | zero => rfl
  | succ r ih => exact code_intro (ih x) (Equiv.refl _) (fun _ => rfl) (fun i => ih (T.hop x i))

theorem tape_same : (T.tape ν).Same T := by
  intro P r f hf
  let g v := f (T.code P r v)
  have hg : Measurable g := meas_discrete f (T.mcode P r)
  have hi : Integrable (fun x : T.V × Cloud A => g x.1) (T.μ.prod (iid ν)) :=
    int_bound (hg.comp measurable_fst) (L:=1) fun _ => hf _
  change (∫ x, f ((T.tape ν).code P r x) ∂T.μ.prod (iid ν)) = ∫ v, g v ∂T.μ
  simp only [T.tape_code ν]
  change (∫ x, g x.1 ∂T.μ.prod (iid ν)) = ∫ v, g v ∂T.μ
  rw [integral_prod _ hi];simp

theorem tape_finite (h : T.FiniteMean) : (T.tape ν).FiniteMean :=
  measurePreserving_fst.integrable_comp_of_integrable h

end
end Bethe.Tree
