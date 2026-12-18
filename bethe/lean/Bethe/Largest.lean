module
public import Bethe.Contraction

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {T : Tree} {c W L s t : ℝ} {d k r n : ℕ} {x y : T.V → ℝ}

variable {D : ℕ → ℕ} {X : ℕ → T.V → ℝ}


def perturbed (T : Tree) (n : ℕ) := T.field (bias n) (bias_pos n).le

theorem perturbed_bound (hW : T.Bounded W) (n : ℕ) : (T.perturbed n).Bounded (W+bias n) :=
  T.field_bounded hW (bias_pos n).le

theorem perturbed_recovery (hc : 0 < c) (hW : T.Bounded W)
    (hX : ∀ n, (T.perturbed n).Wins c (X n)) : ∃ D, T.Recovery c D X := by
  obtain ⟨D,hD⟩ := schedule_exists hc hW
  choose d hd using fun n => schedule_exists hc (perturbed_bound hW n)
  let E (n : ℕ) := D n + (range (n+1)).sup (fun i => d i i)
  have h (n : ℕ) : d n n ≤ E n :=
    (le_sup (f:=fun i => d i i) (mem_range.mpr (Nat.lt_succ_self _))).trans (Nat.le_add_left ..)
  have hl : T.Schedule c E := by
    refine ⟨strictMono_nat_of_lt_succ (fun n => ?_),fun n => ?_⟩
    · exact Nat.add_lt_add_of_lt_of_le (hD.grows (Nat.lt_succ_self n))
        (Finset.sup_mono (range_mono (by omega)))
    exact (cut_best_anti hc hW (show D n ≤ E n from Nat.le_add_right ..)).trans (hD.gap n)
  refine ⟨E,hl,fun n => ⟨(hX n).1.meas,(hX n).1.ok⟩,fun n => ?_⟩
  exact ((cut_best_anti hc (perturbed_bound hW n) (h n)).trans ((hd n).gap n)).trans
    (add_le_add ((hX n).2 (E n)) le_rfl)

theorem Greatest.perturbation (hx : T.Greatest c x) (hc : 0 < c) (hW : T.Bounded W)
    (hX : ∀ n, (T.perturbed n).Wins c (X n)) :
    ∀ᵐ v ∂T.μ, Tendsto (fun n => X n v) atTop (𝓝 (x v)) := by
  obtain ⟨_,h⟩ := perturbed_recovery hc hW hX
  exact h.tends_to_greatest hc hW hx

theorem Greatest.msg_lim (hx : T.Greatest c x) (hc : 0 < c) (hW : T.Bounded W)
    (hX : ∀ n, (T.perturbed n).Wins c (X n)) :
    ∀ᵐ v ∂T.μ, ∀ i ∈ T.ports v, Tendsto (fun n => T.msg c (X n) v i) atTop (𝓝 (T.msg c x v i)) := by
  refine hx.1.1.msg_tendsto hc (fun n => ⟨(hX n).1.meas,(hX n).1.ok⟩)
    (hx.perturbation hc hW hX) ?_
  filter_upwards [(hx.bp hc hW).root] with v hv
  rw [hv];exact spin_lt hc _

theorem Greatest.largest (hx : T.Greatest c x) (hc : 0 < c) (hc1 : c ≤ 1) (hW : T.Bounded W)
    {p : T.V → ℕ → ℝ} (hp : T.Solves c T.b p) : T.Below p (T.msg c x) := by
  choose X hX using fun n => greatest_exists hc (perturbed_bound hW n)
  have h1 (n : ℕ) : T.Solves c (T.perturbed n).b (T.msg c (X n)) :=
    let hs := ((hX n).bp hc (perturbed_bound hW n)).solved
    ⟨hs.meas,hs.eqn⟩
  have h2 (n : ℕ) : T.Nonneg (T.msg c (X n)) :=
    ((hX n).bp hc (perturbed_bound hW n)).nonneg
  have h3 (n : ℕ) : T.Below p (T.msg c (X n)) :=
    hp.compare (h1 n) (h2 n) hc hc1 hW (fun _ => le_add_of_nonneg_right (bias_pos n).le)
      (bias_pos n) (fun v => le_add_of_nonneg_left (T.hb v))
  filter_upwards [hx.msg_lim hc hW (fun n => (hX n).1),ae_all_iff.mpr h3] with v hv hh i hi
  exact ge_of_tendsto (hv i hi) (Eventually.of_forall fun n => hh n i hi)

theorem largest_attains (hc : 0 < c) (hc1 : c ≤ 1) (hW : T.Bounded W) :
    ∃ (x : T.V → ℝ) (u : T.V → ℕ → ℝ), T.Trial c x ∧ T.Achieves c x (T.bethe c) ∧
      T.BP c x u ∧ ∀ p, T.Solves c T.b p → T.Below p u := by
  obtain ⟨x,hx⟩ := greatest_exists hc hW
  rw [bethe_eq hc hW]
  exact ⟨x,_,hx.1.1,hx.1.2,hx.bp hc hW,fun _ => hx.largest hc hc1 hW⟩

end
end Bethe.Tree
