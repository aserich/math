module
public import OddSpin.FanSample

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Approximating conditional moments jointly on every finite sample
The root is the coloured leaf array of a finite fan. Its child laws
are empirical, iterated separately at each recorded cut. -/

open Set OneStep Moment
variable {N l i : ℕ} {ms : List ℝ} {T : Shape}

lemma by_error_mass {X : Type} (P : Law X) {f g : X → ℝ} {c : ℝ}
    (h : ∀ x, |f x - c| ≤ g x) : |P.avg f - c| ≤ P.avg g := by
  apply abs_le.mpr
  constructor
  · have hh := P.mono (f:=fun x => c-f x) (g:=g) fun j => by
      rw [← neg_sub]; exact neg_le.mpr (abs_le.mp (h _)).1
    rw [Law.sub,Law.const] at hh
    linarith
  · simpa only [Law.sub,Law.const] using
      P.mono (f:=fun x => f x-c) (g:=g) fun j => (abs_le.mp (h _)).2

lemma fan_subword (e : Fin l ≃ Address N ms) (v : Assignment N ms) (n : ℕ) (s : Sample l) :
    fanWord (s ∘ e.symm) (Finset.range n) v = subword (indices e v) n s := by
  unfold fanWord subword
  exact Finset.prod_congr rfl fun j _ => by rw [dite_eq_left (indices_lt ..)]; rfl

lemma word_bd (e : Fin l ≃ Address N ms) (v : Assignment N ms) (n : ℕ) (s : Sample l) :
    |subword (indices e v) n s| ≤ 1 := by
  rw [←fan_subword]
  simp [fanWord,Finset.abs_prod]

lemma Record.fan_sample (x : Record) (hm : Ladder 0 (ms++[1]))
    (e : Fin l ≃ Address N (ms++[1])) :
    ∃ P : Law (Sample l), ∀ i T, Good (degree i) T →
      ∀ v : Assignment N (ms++[1]),
        |P.avg (fun s => fanWord (s ∘ e.symm) (Finset.range (degree i)) v) -
          retainedAvg (degree i) ms (Tree.raw x.box (degree i)) T| ≤
          2 * yes (¬Matches 0 T (Finset.range (degree i)) v) := by
  obtain ⟨P,hP⟩ := x.spinArray ms (fan_good e hm)
  refine ⟨P,fun i T ht v => ?_⟩
  simp_rw [fan_subword]
  by_cases hv : Matches 0 T (Finset.range (degree i)) v
  · rw [hP i (indices e v) (fun j _ => indices_lt ..) (hv.inj ht hm (by simp) e)]
    have he := hv.same e
    have hh : EqualAt (degree i) ms T (pick (degree i) (indices e v) (fanTree e)) :=
      fun t h => he t (List.mem_append_left _ h)
    rw [observe_reads _ _ _ _ _ hh]
    simp [hv]
  rw [yes_of hv,mul_one]
  exact (abs_sub _ _).trans ((add_le_add (P.abs_bound (fun _ => word_bd e v _ _))
    (observe_bound (raw_bd x.cube _) _ _ _)).trans (by norm_num))

theorem Record.approx_retained (x : Record) (hm : Ladder 0 (ms++[1]))
    (N : ℕ) [NeZero N] :
    ∃ y : Mark ms, ∀ i T, Good (degree i) T →
      |moment y sign (degree i) T - retainedAvg (degree i) ms (Tree.raw x.box (degree i)) T| ≤
        2 * ((ms++[1]).length * (degree i:ℝ)^2 / N) := by
  let e := (Fintype.equivFin (Address N (ms++[1]))).symm
  obtain ⟨P,hP⟩ := x.fan_sample hm e
  let y : Mark ms := node 0 (P.map fun s => empiricalFan (ms++[1]) (s ∘ e.symm))
  refine ⟨y,fun i T ht => ?_⟩
  have hn : 0 < degree i := by unfold degree; omega
  obtain ⟨Q,hQ,hQ'⟩ := sample_fan N ht.1 (range_small _) hm
  rw [moment_zero y hn ht.1,show kids y = P.map (fun s =>
    empiricalFan (ms++[1]) (s ∘ e.symm)) from rfl,Law.map_avg]
  simp only [moment,←hQ]
  rw [Law.swap P Q]
  refine (by_error_mass Q (hP i T ht)).trans ?_
  rw [Law.scale]
  simp only [Finset.card_range] at hQ'
  exact mul_le_mul_of_nonneg_left hQ' (by norm_num)


end
end OddSpin.Layer
