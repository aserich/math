module
public import UE.FibreLimit
public import UE.MarkedGraph

@[expose] public section
namespace UE.Fibre
open Real Finset Filter Topology
open scoped Classical
noncomputable section
variable {k m n : ℕ} {p ε δ z y : ℝ} {L : ℕ → ℕ}
  {V A M : Type} [Fintype V] [DecidableEq V] [Fintype M] [Fintype A]

theorem permute_rows (x : Table V m k) (g : Equiv.Perm (Fin m)) :
    backbone (x ∘ g) = backbone x := by
  unfold backbone grant
  simp only [Function.comp_apply]
  rw [Equiv.sum_comp g (fun i => inside (x i))]

theorem permute_slots (x : Table V m k) (g : Fin m → Equiv.Perm (Fin k)) :
    backbone (Partial.orient x g) = backbone x := by
  have he (i : Fin m) : inside (Partial.orient x g i) = inside (x i) := by
    funext S
    have hh : (∀ j, x i (g i j) ∈ S) ↔ (∀ j, x i j ∈ S) :=
      by
        constructor
        · intro h j
          simpa using h ((g i).symm j)
        exact fun h j => h (g i j)
    simp only [inside,Partial.orient,Function.comp_apply,hh]
  unfold backbone grant
  simp_rw [he]

variable (W : Rules A M k) (H : Finset V → Finset (V → A) → Prop)

/-- The graph statistic may depend on the unmarked largest optimizer in
    addition to the complete set of solutions. -/
def orderedRisk (x : Table V m k) :=
  Partial.orderMean (Partial.forget W) (H (backbone x)) x

def randomMean (m : ℕ) :=
  (∑ G : Graph V m k, orderedRisk W H (Partial.graphRows G)) /
    (Fintype.card (Graph V m k):ℝ)

def chosenMean (g : Graph V m k → Fin m → Equiv.Perm (Fin k)) :=
  (∑ G : Graph V m k,
    let x := Partial.orient (Partial.graphRows G) (g G)
    Partial.risk (Partial.forget W) (H (backbone x)) x) /
      (Fintype.card (Graph V m k):ℝ)

theorem any_orientation (h : Partial.Invariant (Partial.forget W))
    (g : Graph V m k → Fin m → Equiv.Perm (Fin k)) :
    chosenMean W H g = randomMean W H m := by
  unfold chosenMean randomMean orderedRisk Partial.orderMean
  simp only [permute_slots,Partial.fixed_orientation _ _ h,Dist.const]

theorem over_injections [Nonempty (Graph V m k)] [Nonempty (Fin m ↪ Slice V k)] :
    randomMean W H m =
    (uniformLaw (Fin m ↪ Slice V k)).E
      (fun e => orderedRisk W H (displayRows (arrange V k) e.toFun)) := by
  rw [ordered (arrange (Slice V k) m)]
  let f (G : Graph V m k) := orderedRisk W H (Partial.graphRows G)
  refine Eq.trans (Dist.uniform_E f).symm (Dist.eq _ fun G => ?_)
  refine Eq.trans (Dist.const (uniformLaw (Equiv.Perm (Fin m))) (f G)).symm (Dist.eq _ fun g => ?_)
  change orderedRisk W H (Partial.graphRows G) = orderedRisk W H (Partial.graphRows G ∘ g)
  rw [orderedRisk,orderedRisk,permute_rows,Partial.orderMean_reorder]

theorem over_all_edges [Nonempty V] [Nonempty (Slice V k)]
    (hk : k ≤ Fintype.card V) (m : ℕ) :
    chance (law W .distinct V m) (fun X => H (backbone X.1) (pool W X)) =
      (iid (uniformLaw (Slice V k)) m).E
        (fun y => orderedRisk W H (displayRows (arrange V k) y)) := by
  have : Nonempty (Fin k ↪ V) := inj_ne hk
  let e := (Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => Slice V k)
    (fun _ => Equiv.Perm (Fin k))).symm.trans (Equiv.arrowCongr (Equiv.refl _) (present (arrange V k)))
  rw [chance,law,Dist.prod_E,← emb_slots hk,← iid_map,iid_uniform,iid_uniform,
    ← Dist.uniform_comp e,uniform_product]
  apply Dist.eq
  intro x
  apply Dist.eq
  intro g
  let u := displayRows (arrange V k) x
  change Partial.risk (Partial.forget W) (H (backbone (Partial.orient u g))) (Partial.orient u g) =
    Partial.risk (Partial.forget W) (H (backbone u)) (Partial.orient u g)
  rw [permute_slots]

theorem orderedRisk_nn (x : Table V m k) : 0 ≤ orderedRisk W H x :=
  Partial.orderMean_nn _ _ _

theorem graph_transfer [Nonempty V] (hk : k ≤ Fintype.card V)
    (hm : m ≤ Fintype.card (Slice V k)) (hm' : 2*(m:ℝ)^2 ≤ Fintype.card (Slice V k))
    (hp : chance (law W .distinct V m) (fun X => H (backbone X.1) (pool W X)) ≤ δ/2) :
    randomMean W H m ≤ δ := by
  have : Nonempty (Slice V k) := slice_ne hk
  have : Nonempty (Graph V m k) := slice_ne hm
  have : Nonempty (Fin m ↪ Slice V k) := inj_ne hm
  rw [over_injections]
  rw [over_all_edges W H hk] at hp
  have ht := injection_price hm (fun y => orderedRisk W H (displayRows (arrange V k) y))
    (fun _ => orderedRisk_nn _ _ _)
  have hs : 1/2 ≤ distinctChance (Slice V k) m := by
    refine le_trans ?_ (distinct_lower _ _)
    have hg : (m:ℝ)^2/Fintype.card (Slice V k) ≤ 1/2 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith
  have hh := ht.trans hp
  have hl := (mul_le_mul_of_nonneg_right hs
    ((uniformLaw (Fin m ↪ Slice V k)).nonneg fun _ => orderedRisk_nn W H _)).trans hh
  linarith only [hl]


end
end UE.Fibre
