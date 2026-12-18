module
public import Bethe.Cavity

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {T : Tree} {c W L s t : ℝ} {d k r n : ℕ} {x y : T.V → ℝ}

variable {u p : T.V → ℕ → ℝ} {a b : T.V → ℝ}


theorem positive_part (s : Finset ℕ) (f z : ℕ → ℝ) {H : ℝ}
    (hH : H ≤ 0) (hz : H ≤ ∑ i ∈ s, z i) (he : ∀ i ∈ s, f i + z i = H) :
    ∑ i ∈ s, max (f i) 0 ≤ ∑ i ∈ s, max (z i) 0 := by
  by_cases hh : ∃ j ∈ s, 0 < f j
  · obtain ⟨j,hj,hf⟩ := hh
    let r (i : ℕ) := max (z i) 0 - z i - max (f i) 0
    have hr (i : ℕ) (hi : i ∈ s) : 0 ≤ r i := by
      unfold r
      rw [sub_nonneg,max_le_iff]
      exact ⟨by linarith only [he i hi,hH,le_max_right (z i) 0],sub_nonneg.mpr (le_max_left _ _)⟩
    have ht : -H ≤ r j := by
      unfold r;rw [max_eq_left hf.le];linarith only [he j hj,le_max_right (z j) 0]
    have h := ht.trans (single_le_sum (f:=r) hr hj)
    unfold r at h
    rw [sum_sub_distrib,sum_sub_distrib] at h
    linarith only [h,hz]
  push Not at hh
  exact sum_le_sum fun i hi => (max_eq_right (hh i hi)).trans_le (le_max_right _ _)

def flux (T : Tree) (c : ℝ) (u p : T.V → ℕ → ℝ) (v : T.V) (i : ℕ) :=
  max (T.receive c u v i - T.receive c p v i) 0

theorem flux_limit (hc : 0 < c) (hW : T.Bounded W) (v : T.V) (i : ℕ) :
    |T.flux c u p v i| ≤ 2*(log (1+W) + log (1+W/c)) := by
  have hb (q : T.V → ℕ → ℝ) : |T.receive c q v i| ≤ log (1+W) + log (1+W/c) := by
    have := T.hw v i
    refine (g_abs hc this _).trans (add_le_add ?_ ?_)
    · exact log_le_log (by positivity) (add_le_add le_rfl (hW.2.2 _ _))
    exact log_le_log (by positivity) (add_le_add le_rfl (div_le_div_of_nonneg_right (hW.2.2 _ _) hc.le))
  unfold flux
  rw [abs_of_nonneg (le_max_right _ _)]
  exact (max_le (le_abs_self _) (abs_nonneg _)).trans
    ((abs_sub _ _).trans ((add_le_add (hb u) (hb p)).trans_eq (two_mul _).symm))

theorem flux_flip {v : T.V} {i : ℕ} (h : i ∈ T.ports v) :
    T.flip (T.flux c u p) v i = max (g c (T.w v i) (u v i) - g c (T.w v i) (p v i)) 0 := by
  change max (T.flip (T.receive c u) v i - T.flip (T.receive c p) v i) 0 = _
  have he (q : T.V → ℕ → ℝ) : T.flip (T.receive c q) v i = g c (T.w v i) (q v i) := by
    change g c (T.w (T.move v i) (T.back v i)) (T.flip (T.flip q) v i) = _
    rw [T.same v i h,T.flip_flip q h]
  rw [he,he]

theorem flux_strict (hc : 0 < c) {v : T.V} {i : ℕ} (h : i ∈ T.ports v)
    (hp : p v i < u v i) :
    T.flip (T.flux c u p) v i < max (u v i - p v i) 0 := by
  rw [flux_flip h,max_eq_left (sub_nonneg.mpr hp.le)]
  exact max_lt (g_strict hc (T.hw _ _) hp) (sub_pos.mpr hp)

theorem flux_le (hc : 0 < c) {v : T.V} {i : ℕ} (h : i ∈ T.ports v) :
    T.flip (T.flux c u p) v i ≤ max (u v i - p v i) 0 := by
  rcases lt_or_ge (p v i) (u v i) with hp|hp
  · exact (flux_strict hc h hp).le
  rw [flux_flip h]
  exact max_le ((sub_nonpos.mpr (g_mono hc (T.hw _ _) hp)).trans (le_max_right _ _)) (le_max_right _ _)

/-- Absence of negative flow for ordered total and external fields. -/
theorem Solves.ordered (hu : T.Solves c a u) (hp : T.Solves c b p)
    (hc : 0 < c) (hW : T.Bounded W) (hf : T.FiniteMean)
    (ha : a ≤ᵐ[T.μ] b) (ht : T.total c a u ≤ᵐ[T.μ] T.total c b p) :
    T.Below u p := by
  let r (v : T.V) (i : ℕ) := max (u v i - p v i) 0
  have hl : T.star r ≤ᵐ[T.μ] T.star (T.flux c u p) := by
    filter_upwards [hu.balance,hp.balance,ha,ht] with v h1 h2 h3 h4
    refine positive_part (T.ports v) (fun i => u v i - p v i)
      (fun i => T.receive c u v i - T.receive c p v i) (sub_nonpos.mpr h4) ?_ ?_
    · rw [sum_sub_distrib]
      unfold Tree.total star
      linarith only [h3]
    exact fun i hi => by linarith only [h1 i hi,h2 i hi]
  have hm (i : ℕ) : Measurable (fun v => T.flux c u p v i) :=
    ((hu.meas.received c i).sub (hp.meas.received c i)).max measurable_const
  have hb (v : T.V) (i : ℕ) (_ : i ∈ T.ports v) := flux_limit (u:=u) (p:=p) hc hW v i
  have hj := T.star_int hf (T.mflip hm) (fun v i hi => hb _ _ (T.incidence v i hi))
  have he := ae_eq_of_order hj (T.star_int hf hm hb)
    (hl.mono fun v h => (sum_le_sum (fun _ hi => flux_le (u:=u) (p:=p) hc hi)).trans h)
    (T.transport hf _ hm hb).le
  filter_upwards [he,hl] with v hv hv' i hi
  by_contra! h
  have ht' : T.star (T.flip (T.flux c u p)) v < T.star r v :=
    sum_lt_sum (fun _ hi => flux_le hc hi) ⟨i,hi,flux_strict hc hi h⟩
  exact (ht'.trans_le hv').ne hv

theorem Solves.nonnegative (hu : T.Solves c T.b u) (hc : 0 < c)
    (hW : T.Bounded W) (hf : T.FiniteMean)
    (ht : ∀ᵐ v ∂T.μ, 0 ≤ T.total c T.b u v) : T.Nonneg u :=
  (Solves.zero T c).ordered hu hc hW hf (Eventually.of_forall T.hb)
    (ht.mono fun v h => by simpa [Tree.total,star,receive,flip] using h)

theorem Wins.bp (h : T.Wins c x) (hc : 0 < c) (hW : T.Bounded W)
    (hf : T.FiniteMean) : T.BP c x (T.msg c x) := by
  have hs := h.stationary hc hW hf
  have hu := hs.solves h.1 hc
  have hr := hs.root h.1 hc
  refine ⟨hu,hu.nonnegative hc hW hf ?_,hr⟩
  filter_upwards [hr] with v hv
  apply (spin_strict hc).le_iff_le.mp
  rw [← hv,spin_zero];exact (h.1.ok v).1

end
end Bethe.Tree
