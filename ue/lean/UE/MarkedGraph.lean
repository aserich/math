module
public import UE.MarkedOrders

@[expose] public section
namespace UE.Partial
open Real Finset Filter Topology
noncomputable section
variable {k n m l j : ℕ} {a c b p s y z ε δ : ℝ}
open scoped Classical
variable {A M V : Type} [Fintype A] [Fintype M] [Fintype V] [DecidableEq V]
  {W : Rules A M k} {t : ℝ}


variable (W : Rules A M k) (H : Finset (V → A) → Prop)

theorem graph_transfer [Nonempty V] (hk : k ≤ Fintype.card V)
    (hm : m ≤ Fintype.card (Slice V k)) (hm' : 2*(m:ℝ)^2 ≤ Fintype.card (Slice V k))
    (hp : chance (law W .distinct V m) (fun X => H (solutionSet W X)) ≤ δ/2) :
    randomMean W H m ≤ δ := by
  have : Nonempty (Slice V k) := slice_ne hk
  have : Nonempty (Graph V m k) := slice_ne hm
  have : Nonempty (Fin m ↪ Slice V k) := inj_ne hm
  rw [over_injections]
  rw [over_all_edges W H hk] at hp
  have ht := injection_price hm (fun y => orderMean W H (displayRows (arrange V k) y))
    (fun _ => orderMean_nn _ _ _)
  have hs : 1/2 ≤ distinctChance (Slice V k) m := by
    refine le_trans ?_ (distinct_lower _ _)
    have hg : (m:ℝ)^2/Fintype.card (Slice V k) ≤ 1/2 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith
  have hh := ht.trans hp
  have hl := (mul_le_mul_of_nonneg_right hs
    ((uniformLaw (Fin m ↪ Slice V k)).nonneg fun _ => orderMean_nn W H _)).trans hh
  linarith only [hl]

theorem risk_prefix (hH : ∀ X Y, X ⊆ Y → H X → H Y) (x : Table V (m+l) k) :
    risk W H x ≤ risk W H (m:=m) (fun i => x (i.castAdd l)) := by
  rw [risk,risk,chance,chance,iid_append]
  apply Dist.mono
  intro u
  refine le_trans (Dist.mono _ ?_) (Dist.const _ _).le
  intro v
  apply mask_mono
  apply hH
  intro z hz
  refine mem_filter.mpr ⟨mem_univ _,fun j => ?_⟩
  have hh : solves W (x,Fin.append u v) z := (mem_filter.mp hz).2
  simpa only [Fin.append_left] using hh (j.castAdd l)

theorem orient_prefix (hH : ∀ X Y, X ⊆ Y → H X → H Y) (x : Table V (m+l) k) :
    orderMean W H x ≤ orderMean W H (m:=m) (fun i => x (i.castAdd l)) := by
  let R := uniformLaw (Equiv.Perm (Fin k))
  have hi {m} (x : Table V m k) : orderMean W H x =
      (iid R m).E fun g => risk W H (orient x g) := by
    unfold R
    rw [iid_uniform]; rfl
  rw [hi,hi,iid_append]
  apply Dist.mono
  intro g
  refine le_trans (Dist.mono _ ?_) (Dist.const _ _).le
  intro v
  simpa only [orient,Fin.append_left] using!
    risk_prefix W H hH (m := m) (l := l) (orient x (Fin.append g v))

theorem graph_prefix (hH : ∀ X Y, X ⊆ Y → H X → H Y)
    (hj : j ≤ m) (hm : m ≤ Fintype.card (Slice V k)) :
    randomMean W H m ≤ randomMean W H j := by
  have : Nonempty (Graph V m k) := slice_ne hm
  have : Nonempty (Fin m ↪ Slice V k) := inj_ne hm
  have : Nonempty (Graph V j k) := slice_ne (hj.trans hm)
  have : Nonempty (Fin j ↪ Slice V k) := inj_ne (hj.trans hm)
  rw [over_injections,over_injections,← uniform_prefix (Fin.castLEEmb hj)]
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hj
  exact Dist.mono _ fun _ => orient_prefix W H hH _

def fails (W : Rules A M k) [DecidableEq A] (p t : ℝ) (D : Finset (Fin n → A)) :=
  ¬∃ S : Finset (Fin n), p * n ≤ (S.card:ℝ) ∧ ∀ z ∈ D, ∃ a : A,
    W.common a ∧ (S.card:ℝ) ≤ (S.filter (fun i => z i = a)).card + t * n

def allOrders (W : Rules A M k) (H : Finset (V → A) → Prop) (m : ℕ) (δ : ℝ) :=
  randomMean W H m ≤ δ ∧
    (Invariant W → ∀ g : Graph V m k → Fin m → Equiv.Perm (Fin k), chosenMean W H g ≤ δ)

theorem all_orders (h : randomMean W H m ≤ δ) : allOrders W H m δ :=
  ⟨h,fun hi g => (any_orientation W H hi g).trans_le h⟩

variable [Nonempty A] [DecidableEq A]

theorem simple_low (W : UE.Rules A M k) (hk : 3 ≤ k)
    (hz : 0 < z) (he : truncMean z = k)
    (h0 : 0 ≤ a) (ha : a < density k z)
    (l : ℕ) (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, (m:ℝ) ≤ a*n →
      m ≤ n.choose k ∧ allOrders (forget W) (lowerEvent n m l ε) m δ := by
  filter_upwards [inspect_low W hk hz he h0 ha l hε (half_pos hδ),many_edges hk a]
    with n hn hv
  intro m hm
  obtain ⟨hl,hh⟩ := hv.2 hm
  have hk' : k ≤ n := by omega
  have : NeZero n := ⟨by omega⟩
  have hf := hn m hm True
  rw [finite_event _ _ hk',style,ite_eq_left trivial] at hf
  exact ⟨hl,all_orders _ _ (graph_transfer _ _ (by simpa) (by rwa [edge_capacity])
    (by rwa [edge_capacity]) hf)⟩

/-- Uniform in the complete range up to all k-subsets, with identical
cutoffs for any independently assigned orders under permutation invariance. -/
theorem simple_high (hk : 3 ≤ k) (hz : 0 < z) (he : truncMean z = k) (hy : z < y)
    (h0 : 0 < p) (hp : p < survival y) (ht : 0 < t) (hδ : 0 < δ) :
    ∃ c ∈ Set.Ioo (density k z) (density k y), ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
      c*n ≤ (m:ℝ) → m ≤ n.choose k → allOrders (V := Fin n) W (fails W p t) m δ := by
  obtain ⟨b,hb,hb'⟩ := high_threshold W hk hz he hy h0 hp ht (half_pos hδ)
  obtain ⟨a,ha,ha'⟩ := exists_between hb.2
  have hpos := ((density_pos (by omega) hz).trans hb.1).trans ha
  refine ⟨a,⟨hb.1.trans ha,ha'⟩,?_⟩
  filter_upwards [hb',many_edges hk a,(atRate_law hpos.le).lower ha] with n hn hv hs
  intro m hm hm'
  have hk' : k ≤ n := by omega
  have : NeZero n := ⟨by omega⟩
  have hl := atRate_le hpos.le n
  obtain ⟨hw,hh⟩ := hv.2 hl
  have hle : atRate a n ≤ m := by exact_mod_cast hl.trans hm
  apply all_orders
  refine (graph_prefix W _ ?_ hle (by rwa [edge_capacity])).trans ?_
  · rintro X Y h hX ⟨S,hS,H⟩
    exact hX ⟨S,hS,fun z hz => H z (h hz)⟩
  refine graph_transfer W _ (by simpa) (by rwa [edge_capacity]) (by rwa [edge_capacity]) ?_
  refine (chance_mono _ ?_).trans (hn (Fintype.card_fin n) hs .distinct)
  intro X hx h
  rw [rigid,Fintype.card_fin] at h
  obtain ⟨S,hS,hf⟩ := h
  refine hx ⟨S,hS,?_⟩
  intro v hV
  have hu := hf v (mem_filter.mp hV).2
  rw [closeTo,Fintype.card_fin] at hu
  exact hu

end
end UE.Partial
