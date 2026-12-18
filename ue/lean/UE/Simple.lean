module
public import UE.Invariance

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section

open scoped Classical
variable {A M V D : Type} [Fintype A] [Fintype M] [Fintype V] [Fintype D]
  {k n m l j q : ℕ} {a b c t r p s ε δ : ℝ} {W : Rules A M k}
variable [DecidableEq A] [DecidableEq V]

variable [NeZero q] (H : Finset (V → Fin q) → Prop)

abbrev Graph (V : Type) (m k : ℕ) := Slice (Slice V k) m

def simpleMean (m k : ℕ) :=
  (∑ G : Graph V m k,
    assess H (displayRows (arrange V k) (layout (arrange (Slice V k) m) G))) /
    (Fintype.card (Graph V m k):ℝ)

theorem sample_simple [Nonempty (Graph V m k)] [Nonempty (Fin m ↪ Slice V k)]
    (b : Arrange V k) :
    simpleMean H m k =
    (uniformLaw (Fin m ↪ Slice V k)).E fun e => assess H (displayRows b e.toFun) := by
  rw [ordered (arrange (Slice V k) m)]
  let f (G : Graph V m k) := assess H
    (displayRows (arrange V k) (layout (arrange (Slice V k) m) G))
  refine Eq.trans (Dist.uniform_E f).symm (Dist.eq _ fun G => ?_)
  refine Eq.trans (Dist.const (uniformLaw (Equiv.Perm (Fin m))) (f G)).symm (Dist.eq _ fun g => ?_)
  rw [show f G = _ from any_order H (arrange V k) b (layout (arrange (Slice V k) m) G)]
  exact (reorder H (displayRows b (layout (arrange (Slice V k) m) G)) g).symm

theorem sample_edges [Nonempty V] [Nonempty (Slice V k)] (b : Arrange V k)
    (hk : k ≤ Fintype.card V) (m : ℕ) :
    (iid (slots .distinct V k) m).E (assess H) =
      (iid (uniformLaw (Slice V k)) m).E fun y => assess H (displayRows b y) := by
  have : Nonempty (Fin k ↪ V) := inj_ne hk
  let e := (Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => Slice V k)
    (fun _ => Equiv.Perm (Fin k))).symm.trans (Equiv.arrowCongr (Equiv.refl _) (present b))
  rw [← emb_slots hk,← iid_map,iid_uniform,iid_uniform,← Dist.uniform_comp e,uniform_product]
  apply Dist.eq
  intro y
  refine Eq.trans (Dist.eq _ (g := fun _ => assess H (displayRows b y)) ?_) (Dist.const _ _)
  intro g
  exact reorient H (displayRows b y) g

theorem sample_bound [Nonempty V] [Nonempty (Slice V k)] (hk : k ≤ Fintype.card V)
    (hm : m ≤ Fintype.card (Slice V k)) :
    distinctChance (Slice V k) m * simpleMean H m k ≤
      chance (law (entire q k) .distinct V m) (fun X => H (pool (entire q k) X)) := by
  have : Nonempty (Graph V m k) := slice_ne hm
  have : Nonempty (Fin m ↪ Slice V k) := inj_ne hm
  rw [sample_simple H (arrange V k),over_marks,sample_edges H (arrange V k) hk]
  exact injection_price hm (fun y => assess H (displayRows (arrange V k) y))
    (fun _ => assess_nn _ _)

end
end UE

