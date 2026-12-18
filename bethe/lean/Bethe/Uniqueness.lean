module
public import Bethe.Largest

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {T : Tree} {c W L s t : ℝ} {d k r n : ℕ} {x y : T.V → ℝ}


def curve (T : Tree) (c t : ℝ) := (T.field (max t 0) (le_max_right _ _)).bethe c

theorem curve_field (T : Tree) (c : ℝ) (ht : 0 ≤ t) :
    T.curve c t = (T.field t ht).bethe c := by
  unfold curve
  congr 1
  exact (show ∀ (z : ℝ) (hz : 0 ≤ z), z = t → T.field z hz = T.field t ht from
    by rintro _ _ rfl;rfl) _ _ (max_eq_left ht)

theorem Same.curve {S : Tree} (he : T.Same S) (c : ℝ) : T.curve c = S.curve c :=
  funext fun _ => (he.field (le_max_right _ _)).bethe c

def On (T : Tree) (c t : ℝ) (x : T.V → ℝ) :=
  (T.field (max t 0) (le_max_right _ _)).Wins c x

theorem on_iff (ht : 0 ≤ t) : T.On c t x ↔ (T.field t ht).Wins c x := by
  have h : ∀ (z : ℝ) (hz : 0 ≤ z), z = t → ((T.field z hz).Wins c x ↔ (T.field t ht).Wins c x) := by
    rintro _ _ rfl;rfl
  exact h _ _ (max_eq_left ht)

theorem On.trial (h : T.On c t x) : T.Trial c x := ⟨h.1.meas,h.1.ok⟩

theorem On.floor (h : T.On c t x) (hc : 0 < c) (hW : T.Bounded W) (ht : 0 ≤ t) (d : ℕ) :
    T.curve c t ≤ (T.cut d).value c x + t*T.rootMean x := by
  rw [curve_field _ _ ht,bethe_eq hc (T.field_bounded hW ht),← h.trial.cut_field hc hW d ht]
  exact ((on_iff ht).mp h).2 d

theorem On.support (h : T.On c t x) (hc : 0 < c) (hW : T.Bounded W) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    T.curve c t + (s-t)*T.rootMean x ≤ T.curve c s := by
  rw [curve_field _ _ hs,bethe_eq hc (T.field_bounded hW hs)]
  apply Achieves.le _ (h.trial.field hs) hc (T.field_bounded hW hs)
  intro d
  rw [h.trial.cut_field hc hW]
  linarith only [h.floor hc hW ht d]

theorem On.mean (h : T.On c t x) (hc : 0 < c) (hW : T.Bounded W) (ht : 0 < t)
    (hd : HasDerivAt (T.curve c) L t) : T.rootMean x = L := by
  let f := T.curve c - (fun s => T.curve c t + (s-t)*T.rootMean x)
  have hl : IsLocalMin f t := by
    filter_upwards [lt_mem_nhds ht] with s hs
    change T.curve c t - (T.curve c t+(t-t)*T.rootMean x) ≤ T.curve c s - _
    rw [sub_self,zero_mul,add_zero,sub_self]
    exact sub_nonneg.mpr (h.support hc hW ht.le (le_of_lt hs))
  have ha := hl.hasDerivAt_eq_zero (hd.sub (HasDerivAt.const_add _
    (((hasDerivAt_id' t).sub_const t).mul_const (T.rootMean x))))
  linarith only [ha]

theorem greatest_at (hc : 0 < c) (hW : T.Bounded W) (ht : 0 < t) (hd : HasDerivAt (T.curve c) L t)
    (h : T.On c t x) : (T.field t ht.le).Greatest c x := by
  obtain ⟨y,hy⟩ := greatest_exists hc (T.field_bounded hW ht.le)
  have hm := ((on_iff ht.le).mpr hy.1).mean hc hW ht hd
  have he := h.mean hc hW ht hd
  have ha : x =ᵐ[T.μ] y := ae_eq_of_order (h.trial.integrable hc)
    (((on_iff ht.le).mpr hy.1).trial.integrable hc) (hy.2 x ((on_iff ht.le).mp h))
    (hm.trans he.symm).le
  refine ⟨(on_iff ht.le).mp h,fun z hz => ?_⟩
  exact (hy.2 _ hz).trans ha.symm.le

/-- At a differentiability point all maximizing extensions are the
same function of the original tree. This also covers infinite mean. -/
theorem unique_at (hc : 0 < c) (hW : T.Bounded W) (ht : 0 < t) (hd : HasDerivAt (T.curve c) L t) :
    ∃ F : ℕ → Rule c, ∀ S : Tree, T.Same S → ∀ {W' : ℝ}, S.Bounded W' →
      S.On c t (Rule.limit F S) ∧ ∀ y, S.On c t y → y =ᵐ[S.μ] Rule.limit F S := by
  obtain ⟨F,hF⟩ := deterministic hc (T.field_bounded hW ht.le)
  refine ⟨fun n => (F n).shift ht.le,fun S he _ hw => ?_⟩
  have hg := (hF _ (he.field ht.le) (S.field_bounded hw ht.le)).1
  rw [he.curve] at hd
  refine ⟨(on_iff ht.le).mpr hg.1,fun y hy => ?_⟩
  exact (greatest_at hc hw ht hd hy).unique hg

end
end Bethe.Tree
