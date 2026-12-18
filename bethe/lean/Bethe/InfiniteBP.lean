module
public import Bethe.Flow

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {T : Tree} {c W L s t : ℝ} {d k r n : ℕ} {x y : T.V → ℝ}

variable {D : ℕ → ℕ} {X : ℕ → T.V → ℝ}


def OrderedSend (T : Tree) (c : ℝ) (x : T.V → ℝ) :=
  ∀ᵐ v ∂T.μ, ∀ i ∈ T.ports v, floorProb c ≤ send c (T.w v i) (x v) (x (T.move v i))

theorem Wins.ordered_send (h : T.Wins c x) (hc : 0 < c) (hW : T.Bounded W) (hf : T.FiniteMean) :
    T.OrderedSend c x := by
  filter_upwards [(h.bp hc hW hf).nonneg,(h.stationary hc hW hf).interior hc] with v hv hi i he
  rw [← h.1.sent hc hi, ← spin_zero]
  exact (spin_strict hc).monotone (hv i he)

theorem Stationary.bp (h : T.Stationary c x) (hx : T.Trial c x)
    (hc : 0 < c) (ho : T.OrderedSend c x) : T.BP c x (T.msg c x) := by
  refine ⟨h.solves hx hc,?_,h.root hx hc⟩
  filter_upwards [ho,h.interior hc] with v hv hi i he
  apply (spin_strict hc).le_iff_le.mp
  rw [hx.sent hc hi,spin_zero];exact hv i he

theorem tilted_ports (T : Tree) (hD : StrictMono D) (v : T.V) :
    ∀ᶠ n in atTop, (T.tilted n (D n)).ports v = T.ports v :=
  hD.tendsto_atTop.eventually (T.cut_eventual v)

theorem localTotal_lim (hc : 0 < c) (hD : StrictMono D) (hX : ∀ n, T.Trial c (X n))
    (hx : T.Trial c x) (v : T.V) (hv : Tendsto (fun n => X n v) atTop (𝓝 (x v)))
    (hu : ∀ i ∈ T.ports v, Tendsto (fun n => X n (T.move v i)) atTop (𝓝 (x (T.move v i)))) :
    Tendsto (fun n => (T.tilted n (D n)).localTotal c (X n) v (X n v)) atTop
      (𝓝 (T.localTotal c x v (x v))) := by
  have ht : Tendsto (fun n => T.b v + bias n) atTop (𝓝 (T.b v)) := by simpa using bias_lim.const_add (T.b v)
  have hg (i : ℕ) (hi : i ∈ T.ports v) := tendsto_incoming hc (T.hw v i)
    (hx.unit hc v) (hx.unit hc _) tendsto_const_nhds hv (hu i hi)
    (Eventually.of_forall fun n => ⟨T.hw v i,(hX n).unit hc _,(hX n).unit hc _⟩)
  refine (ht.add (tendsto_finsetSum _ hg)).congr' ?_
  filter_upwards [T.tilted_ports hD v] with n hn
  unfold localTotal
  rw [hn];rfl

theorem stationary_limit (hc : 0 < c) (hD : StrictMono D) (hX : ∀ n, T.Trial c (X n))
    (hx : T.Trial c x) (hl : ∀ᵐ v ∂T.μ, Tendsto (fun n => X n v) atTop (𝓝 (x v)))
    (hs : ∀ n, (T.tilted n (D n)).Stationary c (X n)) : T.Stationary c x := by
  have he : ∀ᵐ v ∂T.μ, ∀ n, X n v = spin c ((T.tilted n (D n)).localTotal c (X n) v (X n v)) :=
    ae_all_iff.mpr hs
  filter_upwards [he,hl,T.ae_move hl] with v hv h1 h2
  exact tendsto_nhds_unique h1 ((tendsto_spin hc
    (localTotal_lim hc hD hX hx v h1 h2)).congr' (Eventually.of_forall fun n => (hv n).symm))

theorem ordered_send_limit (hc : 0 < c) (hD : StrictMono D) (hX : ∀ n, T.Trial c (X n))
    (hx : T.Trial c x) (hl : ∀ᵐ v ∂T.μ, Tendsto (fun n => X n v) atTop (𝓝 (x v)))
    (hs : ∀ n, (T.tilted n (D n)).OrderedSend c (X n)) : T.OrderedSend c x := by
  have he : ∀ᵐ v ∂T.μ, ∀ n, ∀ i ∈ (T.tilted n (D n)).ports v,
      floorProb c ≤ send c (T.w v i) (X n v) (X n (T.move v i)) := ae_all_iff.mpr hs
  filter_upwards [he,hl,T.ae_move hl] with v hv h1 h2 i hi
  refine ge_of_tendsto (tendsto_send hc (T.hw v i) (hx.unit hc v) (hx.unit hc _)
    tendsto_const_nhds h1 (h2 i hi) (Eventually.of_forall fun n =>
      ⟨T.hw v i,(hX n).unit hc _,(hX n).unit hc _⟩)) ?_
  filter_upwards [T.tilted_ports hD v] with n hn
  exact hv n i (hn.symm ▸ hi)

theorem Greatest.bp (h : T.Greatest c x) (hc : 0 < c) (hW : T.Bounded W) :
    T.BP c x (T.msg c x) := by
  obtain ⟨D,hD⟩ := schedule_exists hc hW
  choose X hX using fun n => greatest_exists hc (tilted_bounded hW n (D n))
  have ht (n : ℕ) : T.Trial c (X n) := ⟨(hX n).1.1.meas,(hX n).1.1.ok⟩
  have hm (n : ℕ) := (T.tilted_cap n (D n)).finite
  have hR : T.Recovery c D X := by
    refine ⟨hD,ht,fun n => ?_⟩
    rw [(hX n).1.best hc (tilted_bounded hW n (D n)) (hm n)]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hl := hR.tends_to_greatest hc hW h
  have hs := stationary_limit hc hD.grows ht h.1.1 hl
    (fun n => (hX n).1.stationary hc (tilted_bounded hW n (D n)) (hm n))
  exact hs.bp h.1.1 hc (ordered_send_limit hc hD.grows ht h.1.1 hl
    (fun n => (hX n).1.ordered_send hc (tilted_bounded hW n (D n)) (hm n)))

def bpLevels (T : Tree) (c : ℝ) : Set ℝ :=
  {s | ∃ (S : Tree) (L : ℝ) (x : S.V → ℝ) (u : S.V → ℕ → ℝ),
    T.Same S ∧ S.Bounded L ∧ S.Trial c x ∧ S.BP c x u ∧ S.Achieves c x s}

/-- Restricting the joint-law optimization to nonnegative solutions of
the directed cavity equations preserves the maximum. -/
theorem bp_maximum (hc : 0 < c) (hW : T.Bounded W) : IsGreatest (T.bpLevels c) (T.bethe c) := by
  obtain ⟨x,hx⟩ := greatest_exists hc hW
  rw [bethe_eq hc hW]
  refine ⟨⟨T,W,x,_,.refl T,hW,hx.1.1,hx.bp hc hW,hx.1.2⟩,?_⟩
  rintro s ⟨S,L,y,_,he,hs,hy,_,ha⟩
  exact (optimum_max hc hW).2 ⟨S,L,y,he,hs,hy,ha⟩

end
end Bethe.Tree
