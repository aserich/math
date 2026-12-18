module
public import UE.PartialThreshold
public import UE.SimpleLimit

@[expose] public section
namespace UE.Partial
open Real Finset Filter Topology
noncomputable section
variable {k n m l j : ℕ} {a c b p s y z ε δ : ℝ}
open scoped Classical
variable {A M V : Type} [Fintype A] [Fintype M] [Fintype V] [DecidableEq V]
  {W : Rules A M k} {t : ℝ}


def solutionSet (W : Rules A M k) (X : Sample V M m k) :=
  univ.filter (solves W X)

def risk (W : Rules A M k) (H : Finset (V → A) → Prop) (x : Table V m k) :=
  chance (iid W.law m) fun s => H (solutionSet W (x,s))

/-- Slot invariance is an equality in distribution, including when several
distinct marks induce the same predicate. No bijection on marks is needed. -/
def Invariant (W : Rules A M k) :=
  ∀ (g : Equiv.Perm (Fin k)) (f : (Row A k → Prop) → ℝ),
    W.law.E (fun i => f (fun u => W.test i (u ∘ g))) = W.law.E (fun i => f (W.test i))

def orient (x : Table V m k) (g : Fin m → Equiv.Perm (Fin k)) :=
  fun i => x i ∘ g i

variable (W : Rules A M k) (H : Finset (V → A) → Prop)

omit [DecidableEq V] [Fintype A] in
theorem iid_turn (h : Invariant W) (g : Fin m → Equiv.Perm (Fin k))
    (f : (Fin m → Row A k → Prop) → ℝ) :
    (iid W.law m).E (fun s => f (fun i u => W.test (s i) (u ∘ g i))) =
      (iid W.law m).E (fun s => f (W.test ∘ s)) := by
  induction m with
  | zero =>
    rw [iid_zero,iid_zero]
    exact congrArg f (Subsingleton.elim _ _)
  | succ m ih =>
    rw [iid_succ,iid_succ,Dist.swap,Dist.swap W.law]
    have hx (a : M) (s : Config M m) :
        (fun i u => W.test ((Fin.cons a s : Config M (m+1)) i) (u ∘ g i)) =
          (Fin.cons (fun u => W.test a (u ∘ g 0))
            (fun i u => W.test (s i) (u ∘ g i.succ)) : Fin (m+1) → Row A k → Prop) := by
      funext i
      cases i using Fin.cases <;> simp
    have hu (a : M) (s : Config M m) :
        W.test ∘ (Fin.cons a s : Config M (m+1)) =
           (Fin.cons (W.test a) (W.test ∘ s) : Fin (m+1) → Row A k → Prop) := by
      funext i; cases i using Fin.cases <;> simp
    simp_rw [hx,hu]
    let F (v : Fin m → Row A k → Prop) := W.law.E fun a => f (Fin.cons (W.test a) v)
    refine Eq.trans ?_ (ih (fun i => g i.succ) F)
    apply Dist.eq
    intro s
    exact h (g 0) (fun u => f (Fin.cons u (fun i v => W.test (s i) (v ∘ g i.succ))))

theorem fixed_orientation (h : Invariant W) (x : Table V m k) (g : Fin m → Equiv.Perm (Fin k)) :
    risk W H (orient x g) = risk W H x := by
  refine Eq.trans ?_ ((iid_turn W h g (fun T => mask (H
    (univ.filter (fun v => ∀ i, T i (v ∘ x i)))))).trans ?_)
  all_goals
    apply Dist.eq
    intro s
    apply congrArg mask
    apply congrArg H
    ext z
    simp only [solutionSet,mem_filter,mem_univ,true_and,solves,orient,Function.comp_apply,
      Function.comp_assoc]

theorem risk_reorder (x : Table V m k) (g : Equiv.Perm (Fin m)) :
    risk W H (x ∘ g) = risk W H x := by
  let e := Equiv.arrowCongr g.symm (Equiv.refl M)
  rw [risk,risk,chance,chance,Dist.E,Dist.E,← Equiv.sum_comp e]
  apply sum_congr rfl
  intro s _
  change (∏ i, W.law (s (g i))) * mask (H (solutionSet W (x ∘ g,s ∘ g))) = _
  rw [Equiv.prod_comp g (fun i => W.law (s i))]
  congr 3
  ext z
  simp only [solutionSet,mem_filter,mem_univ,true_and,solves,Function.comp_apply]
  constructor
  · intro h i; simpa using h (g.symm i)
  exact fun h i => h (g i)

/-- Average over a fresh, independent permutation of each edge. -/
def orderMean (x : Table V m k) :=
  (uniformLaw (Fin m → Equiv.Perm (Fin k))).E fun g => risk W H (orient x g)

theorem orderMean_nn (x : Table V m k) : 0 ≤ orderMean W H x :=
  Dist.nonneg _ fun _ => chance_nn _ _

theorem orderMean_reorder (x : Table V m k) (g : Equiv.Perm (Fin m)) :
    orderMean W H (x ∘ g) = orderMean W H x := by
  let e := Equiv.arrowCongr g.symm (Equiv.refl (Equiv.Perm (Fin k)))
  rw [orderMean,orderMean,← Dist.uniform_comp e]
  exact Dist.eq _ fun h => risk_reorder W H (orient x h) g

/-- Uniform unordered graph with a canonical listing of its edges. -/
def graphRows (G : Graph V m k) :=
  displayRows (arrange V k) (layout (arrange (Slice V k) m) G)

def randomMean (m : ℕ) :=
  (∑ G : Graph V m k, orderMean W H (graphRows G)) / (Fintype.card (Graph V m k):ℝ)

/-- The chosen orders may depend jointly on the whole graph. -/
def chosenMean (g : Graph V m k → Fin m → Equiv.Perm (Fin k)) :=
  (∑ G : Graph V m k, risk W H (orient (graphRows G) (g G))) / (Fintype.card (Graph V m k):ℝ)

theorem any_orientation (h : Invariant W) (g : Graph V m k → Fin m → Equiv.Perm (Fin k)) :
    chosenMean W H g = randomMean W H m := by
  unfold chosenMean randomMean orderMean
  simp only [fixed_orientation W H h,Dist.const]

theorem over_injections [Nonempty (Graph V m k)] [Nonempty (Fin m ↪ Slice V k)] :
    randomMean W H m =
    (uniformLaw (Fin m ↪ Slice V k)).E
      (fun e => orderMean W H (displayRows (arrange V k) e.toFun)) := by
  rw [ordered (arrange (Slice V k) m)]
  let f (G : Graph V m k) := orderMean W H (graphRows G)
  refine Eq.trans (Dist.uniform_E f).symm (Dist.eq _ fun G => ?_)
  refine Eq.trans (Dist.const (uniformLaw (Equiv.Perm (Fin m))) (f G)).symm (Dist.eq _ fun g => ?_)
  exact (orderMean_reorder W H (graphRows G) g).symm

theorem over_all_edges [Nonempty V] [Nonempty (Slice V k)]
    (hk : k ≤ Fintype.card V) (m : ℕ) :
    chance (law W .distinct V m) (fun X => H (solutionSet W X)) =
      (iid (uniformLaw (Slice V k)) m).E
        (fun y => orderMean W H (displayRows (arrange V k) y)) := by
  have : Nonempty (Fin k ↪ V) := inj_ne hk
  let e := (Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => Slice V k)
    (fun _ => Equiv.Perm (Fin k))).symm.trans (Equiv.arrowCongr (Equiv.refl _) (present (arrange V k)))
  rw [chance,law,Dist.prod_E,← emb_slots hk,← iid_map,iid_uniform,iid_uniform,
    ← Dist.uniform_comp e,uniform_product]
  rfl

end
end UE.Partial
