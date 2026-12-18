module
public import Cycles.Frequencies

@[expose] public section
namespace Cycles
noncomputable section
open Real Filter Topology

universe u
variable {T : Type u}

/-- Approximation by a local observable with a further truncation index. -/
def Tracks (v t : ℕ → T → ℝ) :=
  ∀ ε > (0:ℝ), ∀ᶠ k in atTop, ∀ᶠ j in atTop, ∀ p, |v j p - t k p| < ε

def atLimit (t : ℕ → T → ℝ) (p : T) := limUnder atTop (fun k => t k p)

namespace Tracks
variable {v t : ℕ → T → ℝ}

theorem close (h : Tracks v t) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k in atTop, ∀ᶠ l in atTop, ∀ p, |t k p - t l p| < ε := by
  have ha := h (ε/2) (by linarith)
  filter_upwards [ha] with k hk
  filter_upwards [ha] with l hl p
  obtain ⟨j,hj,hj'⟩ := (hk.and hl).exists
  rw [abs_lt]
  obtain ⟨a,b⟩ := abs_lt.mp (hj p)
  obtain ⟨c,d⟩ := abs_lt.mp (hj' p)
  constructor <;> linarith

theorem tends (h : Tracks v t) (p : T) : Tendsto (fun k => t k p) atTop (𝓝 (atLimit t p)) := by
  apply tendsto_nhds_limUnder
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε he
  obtain ⟨n,hn⟩ := eventually_atTop.1 (h (ε/2) (by linarith))
  refine ⟨n,?_⟩
  intro k hk l hl
  obtain ⟨j,hj,hj'⟩ := ((hn k hk).and (hn l hl)).exists
  obtain ⟨a,b⟩ := abs_lt.mp (hj p)
  obtain ⟨c,d⟩ := abs_lt.mp (hj' p)
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

theorem uniform (h : Tracks v t) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ p, |v j p - atLimit t p| < ε := by
  obtain ⟨k,hk,hl⟩ := ((h (ε/3) (by linarith)).and
    (h.close (show 0 < ε/3 by linarith))).exists
  filter_upwards [hk] with j hj p
  have ht : |t k p - atLimit t p| ≤ ε/3 :=
    le_of_tendsto ((tendsto_const_nhds.sub (h.tends p)).abs)
      (hl.mono fun _ h' => (h' p).le)
  obtain ⟨a,b⟩ := abs_lt.mp (hj p)
  obtain ⟨c,d⟩ := abs_le.mp ht
  rw [abs_lt]
  constructor <;> linarith

theorem limit (h : Tracks v t) (p : T) : Tendsto (fun j => v j p) atTop (𝓝 (atLimit t p)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  exact (h.uniform he).mono fun _ hj => by rw [Real.dist_eq]; exact hj p

end Tracks

/-- Uniform fixed-radius convergence and a uniform finite comparison imply
the infinite variational principle. -/
theorem variational_limit {Y : ℕ → Type u} [∀ s, Nonempty (Y s)]
    {P : ℕ → ℝ} {f : ℕ → ∀ s, Y s → ℝ} {g : ∀ s, Y s → ℝ} {err : ℕ → ℝ}
    (uniform : ∀ s, ∀ ε > (0:ℝ), ∀ᶠ j in atTop, ∀ p, |f j s p - g s p| < ε)
    (upper : ∀ j s p, f j s p ≤ P j)
    (lower : ∀ j s, 1 ≤ s → ∃ p, P j ≤ f j s p + err s)
    (vanish : Tendsto err atTop (𝓝 0))
    {C : ℝ} (bounded : ∀ j s p, f j s p ≤ C) :
    Tendsto P atTop (𝓝 (⨆ s, ⨆ p, g s p)) := by
  have ht (s : ℕ) (p : Y s) : Tendsto (fun j => f j s p) atTop (𝓝 (g s p)) := by
    rw [Metric.tendsto_nhds]
    intro ε he
    exact (uniform s ε he).mono fun _ h => by rw [Real.dist_eq]; exact h p
  have hb (s : ℕ) (p : Y s) : g s p ≤ C :=
    le_of_tendsto (ht s p) (Eventually.of_forall fun j => bounded j s p)
  have hsup (s : ℕ) (p : Y s) : g s p ≤ ⨆ s, ⨆ p, g s p := by
    exact (le_ciSup (f := g s) ⟨C,Set.forall_mem_range.mpr (hb s)⟩ p).trans
      (le_ciSup (f := fun s => ⨆ p, g s p)
        ⟨C,Set.forall_mem_range.mpr (fun i => ciSup_le (hb i))⟩ s)
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨s,hs⟩ := exists_lt_of_lt_ciSup ha
    obtain ⟨p,hp⟩ := exists_lt_of_lt_ciSup hs
    exact ((ht s p).eventually (lt_mem_nhds hp)).mono fun j hj =>
      lt_of_lt_of_le hj (upper j s p)
  intro a ha
  let V := ⨆ s, ⨆ p, g s p
  have he : 0 < (a-V)/2 := half_pos (sub_pos.mpr ha)
  obtain ⟨s,hs,hs'⟩ := ((vanish.eventually (gt_mem_nhds he)).and (eventually_ge_atTop 1)).exists
  filter_upwards [uniform s _ he] with j hj
  obtain ⟨p,hp⟩ := lower j s hs'
  have hh : g s p ≤ V := hsup _ _
  linarith only [hp,hh,(abs_lt.mp (hj p)).2,show err s < (a-V)/2 from hs]

end
end Cycles
