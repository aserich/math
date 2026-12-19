module
public import OddSpin.ReadTriple

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # The fourth path
The three possible attachments give the two existing branch times
and one independent uniform time, in an order depending on the tree.
-/

open Replica Set

lemma min_max_sum (f : ℝ → ℝ) (s t : ℝ) :
    f (min s t) + f (max s t) = f s + f t := by
  rcases le_total s t with h|h
  · rw [min_eq_left h,max_eq_right h]
  rw [min_eq_right h,max_eq_left h,add_comm]

lemma fourth_sort {T : Shape} {u : ℝ} (h : Valid 3 T) (hu : u ∈ Ico (0:ℝ) 1)
    (f : Qu → ℝ) :
    f (fourthView (add T 3 0 u)) + f (fourthView (add T 3 1 u)) +
      f (fourthView (add T 3 2 u)) =
    f (triple T,u) + f (atomA (triple T)) + f (atomB (triple T)) := by
  have ht (i) : fourthView (add T 3 i u) =
      (triple T,min (T i 2) (max (born T i) u)) := by
    unfold fourthView triple
    rw [add_old (by decide) (by decide),add_old (by decide) (by decide),
      add_old (by decide) (by decide),add_rev (by decide)]
  rw [ht,ht,ht,show born T 0 = 0 by simp [born],max_eq_right hu.1,
    born1,h.comm 1 0,born2,h.comm 2 0,h.comm 2 1,h.refl (by decide : 2<3),
    min_eq_right (max_le (max_le (h.le _ _) (h.le _ _)) hu.2.le)]
  let F := fun t => f (triple T,t)
  change F (min (T 0 2) u) + F (min (T 1 2) (max (T 0 1) u)) +
    F (max (max (T 0 2) (T 1 2)) u) =
    F u + F (T 0 2) + F (T 1 2)
  rcases le_or_gt (T 1 2) (T 0 1) with hz | hz
  · rw [min_eq_left (hz.trans (le_max_left _ _)),
      max_eq_left (show T 1 2 ≤ T 0 2 from h.lift hz le_rfl)]
    linarith only [min_max_sum F (T 0 2) u]
  have hs : T 0 2 = T 0 1 := by
    rw [h.comm 0 2,h.comm 0 1]
    exact h.equal le_rfl ((h.comm _ _).trans_lt hz)
  have hv := min_max_sum F (T 1 2) (max (T 0 1) u)
  rw [← max_assoc (T 1 2),max_eq_left hz.le] at hv
  rw [hs,max_eq_right hz.le]
  linarith only [min_max_sum F (T 0 1) u,hv]

lemma read_four : MeasurePreserving fourthView (law 4) μ₄ := by
  apply preserving_of_tests fourthView_meas
  intro f hf
  obtain ⟨C,hb⟩ := hf.bd
  rw [grow_integral (f:=fun T => f (fourthView T)) (by decide : 0<3)
    (hf.meas.comp fourthView_meas) (fun _ => hb _),
    avg4 hf.meas hb,←read_three.map_eq,
    integral_map read_three.measurable.aemeasurable (cond4_meas hf.meas).aestronglyMeasurable,
    ←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [valid_ae 3] with T hT
  let G := fun i u => f (fourthView (add T 3 i u))
  have hi (i) : Integrable (G i) Replica.unit :=
    (hf.comp (fourthView_meas.comp ((add_meas 3 i).comp (measurable_const.prodMk measurable_id)))).int _
  have hp := integral_congr_ae (μ:=Replica.unit)
    (f:=fun u => G 0 u + G 1 u + G 2 u)
    (g:=fun u => f (triple T,u)+ f (atomA (triple T))+f (atomB (triple T)))
    (inside_unit.mono (fun _ hu => fourth_sort hT hu f))
  have hj : Integrable (fun u => f (triple T,u)) Replica.unit :=
    (hf.comp (measurable_const.prodMk measurable_id)).int _
  rw [integral_add (f:=fun u => G 0 u+G 1 u) ((hi 0).add (hi 1)) (hi 2),integral_add (hi 0) (hi 1),
    integral_add (f:=fun u => f (triple T,u)+f (atomA (triple T))) (hj.add (integrable_const _)) (integrable_const _),integral_add hj (integrable_const _)] at hp
  simp only [integral_const,probReal_univ,one_smul,G] at hp
  simp only [fresh,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.cast_ofNat,cond4]
  linarith only [hp]


end
end OddSpin.Layer
