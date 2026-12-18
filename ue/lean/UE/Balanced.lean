module
public import UE.RecordedPrices
public import UE.Orientation

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {k n m l j : ℕ} {a c b p s y z ε δ : ℝ}

namespace Allocation
variable {V : Type} [Fintype V] [DecidableEq V]
    {x : Table V m k} {u : Fin m → V → ℝ}


/-- The weights on all occurrences of the same vertex in a row are combined. -/
def feasible (x : Table V m k) (u : Fin m → V → ℝ) :=
  (∀ i v, 0 ≤ u i v) ∧ (∀ i, ∑ v, u i v = 1) ∧
  (∀ i v, v ∉ occurrences x i → u i v = 0)

def load (u : Fin m → V → ℝ) (v : V) := ∑ i, u i v

def cost (u : Fin m → V → ℝ) (b : ℝ) := ∑ v, max (load u v-b) 0

def balanced (x : Table V m k) (u : Fin m → V → ℝ) :=
  feasible x u ∧ ∀ i v w, 0 < u i v → w ∈ occurrences x i → load u v ≤ load u w

theorem lower (h : feasible x u) (b : ℝ) : hall b x ≤ cost u b := by
  apply peak_le
  intro S
  rw [grant_apply,debit]
  have hh (i : Fin m) : inside (x i) S ≤ ∑ v ∈ S, u i v := by
    rw [inside]
    split
    next hi =>
      have he : ∑ v ∈ S, u i v = ∑ v, u i v :=
        sum_subset (subset_univ _) fun v _ hv => h.2.2 i v fun hh =>
          hv (((internal_iff ..).mp (mem_filter.mpr ⟨mem_univ _,hi⟩)) hh)
      rw [he,h.2.1]
    exact sum_nonneg fun _ _ => h.1 _ _
  have hs := sum_le_sum (s:=univ) (fun i _ => hh i)
  rw [sum_comm] at hs
  calc
    _ ≤ ∑ v ∈ S, (load u v - b) := by
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
      unfold load
      linarith
    _ ≤ ∑ v ∈ S, max (load u v - b) 0 := sum_le_sum fun _ _ => le_max_left ..
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => le_max_right ..

theorem optimum (h : balanced x u) (b : ℝ) :
    cost u b = balance x b (level (load u) b) ∧ cost u b = hall b x := by
  let S := level (load u) b
  have hh (i : Fin m) : inside (x i) S = ∑ v ∈ S, u i v := by
    rw [inside]
    split
    next hi =>
      rw [sum_subset (subset_univ _) (fun v _ hv => h.1.2.2 i v fun hh =>
        hv (((internal_iff ..).mp (mem_filter.mpr ⟨mem_univ _,hi⟩)) hh)),h.1.2.1]
    next hi =>
      symm
      refine sum_eq_zero fun v hv => ?_
      apply le_antisymm _ (h.1.1 _ _)
      by_contra! hpos
      exact hi fun j => level_mem.mpr ((level_mem.mp hv).trans
        (h.2 i v (x i j) hpos (mem_image_of_mem _ (mem_univ j))))
  have he : cost u b = balance x b S := by
    have hs : cost u b = ∑ v ∈ S, (load u v-b) := by
      refine (sum_subset (f:=fun v => max (load u v-b) 0) (subset_univ S) ?_).symm.trans ?_
      · exact fun v _ hv => max_eq_right (sub_nonpos.mpr
          (le_of_not_ge (fun hh => hv (level_mem.mpr hh))))
      · exact sum_congr rfl fun v hv => max_eq_left (sub_nonneg.mpr (level_mem.mp hv))
    rw [hs,balance,grant_apply,debit,sum_sub_distrib,sum_const,nsmul_eq_mul]
    simp only [hh,load]
    rw [sum_comm]; ring
  exact ⟨he,le_antisymm (he.le.trans (to_peak _ S)) (lower h.1 b)⟩

theorem compact_weights (x : Table V m k) : IsCompact {u | feasible x u} := by
  have hc : IsClosed {u | feasible x u} := by
    simp only [feasible,Set.ofPred_and,Set.ofPred_forall]
    refine IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun v =>
      isClosed_le continuous_const (by fun_prop)) (.inter
        (isClosed_iInter fun i => isClosed_eq (by fun_prop) continuous_const)
        (isClosed_iInter fun i => isClosed_iInter fun v =>
          isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const))
  apply (isCompact_Icc : IsCompact (Set.Icc (0 : Fin m → V → ℝ) 1)).of_isClosed_subset hc
  intro u hu
  change feasible x u at hu
  exact ⟨hu.1,fun i v => (single_le_sum (f:=u i) (fun v _ => hu.1 i v)
    (mem_univ v)).trans_eq (hu.2.1 i)⟩

theorem exists_weights (x : Table V m k) (hk : 0 < k) : {u | feasible x u}.Nonempty := by
  let z : Fin k := ⟨0,hk⟩
  refine ⟨fun i v => if v = x i z then 1 else 0, ?_⟩
  refine ⟨fun i v => ?_, fun i => ?_, fun i v hv => ?_⟩
  · dsimp; split <;> norm_num
  · simp
  · exact ite_eq_right fun h => hv (mem_image.mpr ⟨z,mem_univ _,h.symm⟩)


def adjust (u : Fin m → V → ℝ) (i : Fin m) (v w : V) (δ : ℝ) (j : Fin m) (y : V) :=
  u j y + (if j = i ∧ y = w then δ else 0) - (if j = i ∧ y = v then δ else 0)

theorem adjust_ok (h : feasible x u) (i : Fin m) (v w : V) (hw : w ∈ occurrences x i)
    (hδ : 0 < δ) (hd : δ ≤ u i v) : feasible x (adjust u i v w δ) := by
  refine ⟨?_,?_,?_⟩
  · intro j y
    have := h.1 j y
    unfold adjust
    split_ifs with h1 h2 h2
    · linarith
    · linarith
    · obtain ⟨rfl,rfl⟩ := h2
      linarith
    · linarith
  · intro j
    by_cases hj : j = i <;> simp [adjust,hj,sum_add_distrib,sum_sub_distrib,h.2.1]
  · intro j y hy
    have ha : ¬(j = i ∧ y = w) := by rintro ⟨rfl,rfl⟩;contradiction
    have hb : ¬(j = i ∧ y = v) := by
      rintro ⟨rfl,rfl⟩
      exact (hδ.trans_le hd).ne' (h.2.2 _ _ hy)
    simp [adjust,h.2.2 _ _ hy,ha,hb]

def energy (u : Fin m → V → ℝ) := ∑ v, load u v ^ 2

omit [DecidableEq V] in
theorem energy_continuous : Continuous (energy (V:=V) (m:=m)) := by
  unfold energy load; fun_prop

theorem improvement (i : Fin m) (v w : V)
    (hδ : 0 < δ) (hd : δ < load u v - load u w) :
    energy (adjust u i v w δ) < energy u := by
  have hn : v ≠ w := fun hh => by rw [hh] at hd; linarith
  have hu (y : V) : load (adjust u i v w δ) y =
      load u y + (if y = w then δ else 0) - (if y = v then δ else 0) := by
    by_cases h : y = w <;> by_cases h' : y = v <;>
      simp only [load,adjust,sum_add_distrib,sum_sub_distrib,h,h',hn,hn.symm] <;> simp_all
  have he (y : V) : load (adjust u i v w δ) y ^ 2 =
      load u y ^ 2 + (if y = w then 2*δ*load u w + δ^2 else 0) +
        (if y = v then δ^2 - 2*δ*load u v else 0) := by
    rw [hu]
    by_cases h : y = w
    · subst y; simp [hn.symm];ring
    by_cases h' : y = v
    · subst y; simp [hn];ring
    simp [h,h']
  simp only [energy,he,sum_add_distrib]
  simp
  nlinarith [mul_pos hδ (sub_pos.mpr hd)]

theorem exists_balanced (x : Table V m k) (hk : 0 < k) : ∃ u, balanced x u := by
  obtain ⟨u,hu,he⟩ := (compact_weights x).exists_isMinOn (exists_weights x hk)
    energy_continuous.continuousOn
  refine ⟨u,hu,?_⟩
  intro i v w hv hw
  by_contra! h
  obtain ⟨δ,hδ,hd⟩ := exists_between (lt_min hv (sub_pos.mpr h))
  exact (he (adjust_ok hu i v w hw hδ (le_of_lt (lt_min_iff.mp hd).1))).not_gt
    (improvement i v w hδ (lt_min_iff.mp hd).2)

theorem minimum_overload (x : Table V m k) (hk : 0 < k) :
    ∃ u, balanced x u ∧ ∀ b : ℝ, cost u b = hall b x ∧
      IsLeast ((fun v => cost v b) '' {v | feasible x v}) (hall b x) := by
  obtain ⟨u,h⟩ := exists_balanced x hk
  refine ⟨u,h,fun b => ⟨(optimum h b).2,⟨u,h.1,(optimum h b).2⟩,?_⟩⟩
  rintro _ ⟨v,hv,rfl⟩
  exact lower hv b

end Allocation

