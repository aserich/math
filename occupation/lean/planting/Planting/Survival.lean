module
public import Planting.Twin

@[expose] public section
namespace Occupy.Dual
open Finset Filter Topology Real
open scoped Classical
noncomputable section

variable {r s k n m d h L : ℕ} {A : Batch r s d}
variable {e : Ports n d ≃ Ports m k} {i j : Fin n} {u v w : Fin m}

/-- The selected half-lengths are one for edges of size three and up,
and two for ordinary graphs. -/
def start (d : ℕ) := if d = 2 then 2 else 1

def retained (n m d k : ℕ) :=
  univ.filter (fun e : Ports n d ≃ Ports m k => Simple e ∧ Function.Injective (row (adj e)))

abbrev keep (X : Batch r s d) := retained X.n X.m d (r+s)

theorem mem_retained : e ∈ retained n m d k ↔ Simple e ∧ Function.Injective (row (adj e)) :=
  by simp [retained]

theorem retain_sub (X : Batch r s d) : keep X ⊆ avoid (start d) X := by
  intro e he
  rw [avoid,mem_filter,and_iff_right (mem_univ _),start]
  have hh := mem_retained.mp he
  split
  next h => subst d; exact twins_iff.mp hh
  next => exact hh.1.no

theorem keep_spaced (P : Params r s d) {X : Batch r s d} {e : Wire X}
    (h : e ∈ avoid (start d) X) (he : Spaced 2 e) : e ∈ keep X := by
  rw [avoid,mem_filter,and_iff_right (mem_univ _),start] at h
  rw [keep,mem_retained]
  split at h
  next hh => subst d; exact twins_iff.mpr h
  next hh =>
    exact ⟨h.isSimple,no_duplicates (by have := P.hd2; omega) h.isSimple he⟩

theorem mass_limit (P : Params r s d) :
    Tendsto (fun X => prob univ (fun e => e ∈ keep X)) (large r s d)
      (𝓝 (noRate d (r+s) (start d))) := by
  have hh := (avoid_limit P (start d)).sub (spacing_limit P 2)
  rw [sub_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hh (avoid_limit P (start d)) ?_
    (fun X => prob_mono fun _ _ he => retain_sub X he)
  intro X
  rw [sub_le_iff_le_add]
  refine le_trans (prob_mono ?_) (prob_union _ _ _)
  exact fun e _ he => or_iff_not_imp_right.mpr fun hn => keep_spaced P he (not_not.mp hn)

theorem retained_ne (P : Params r s d) : ∀ᶠ X in large r s d, (keep X).Nonempty := by
  filter_upwards [(mass_limit P).eventually (lt_mem_nhds (exp_pos _))] with X hx
  by_contra hn
  rw [not_nonempty_iff_eq_empty] at hn
  simp [hn,prob,av] at hx

theorem pass (P : Params r s d) (p : ∀ X : Batch r s d, Wire X → Prop)
    (ht : Tendsto (fun X => prob univ (p X)) (large r s d) (𝓝 0)) :
    Tendsto (fun X => prob (keep X) (p X)) (large r s d) (𝓝 0) := by
  have hh := ht.div (mass_limit P) (exp_pos _).ne'
  rw [zero_div] at hh
  exact squeeze_zero (fun _ => prob_nn _ _)
    (fun X => av_restrict _ fun _ => by split <;> norm_num) hh

end
end Occupy.Dual
