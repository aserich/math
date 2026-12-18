module
public import Bethe.Forecast

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Bethe.Frame Greedy Levels
open scoped Classical

variable {I X : Type}

/-- A single-site change and the locality of its energy cost. -/
def SiteStep (i : I) (y z : I → X) := ∀ j, j ≠ i → z j = y j

structure LocalCost (F : Frame I) (H : (I → X) → ℝ) (k : ℕ) (D : ℝ) : Prop where
  bounded : ∀ i y z, SiteStep i y z → |H z - H y| ≤ D
  invariant : ∀ {i j e}, F.Iso k i j e → ∀ y z y' z', SiteStep i y z → SiteStep j y' z' →
    (∀ a ∈ F.B k i, y' (e a) = y a) → (∀ a ∈ F.B k i, z' (e a) = z a) →
    H z - H y = H z' - H y'

variable [Fintype I] [DecidableEq I] [Fintype X] [LinearOrder X] [OrderBot X]

omit [Fintype I] in
theorem state_congr {s t : Finset (Col I X)} {i j : I}
    (h : ∀ x, (i,x) ∈ s ↔ (j,x) ∈ t) : state s i = state t j := by
  unfold state
  have e : (univ.filter fun x => (i,x) ∈ s) = (univ.filter fun x => (j,x) ∈ t) := by
    ext x; simp [h]
  rw [e]

omit [Fintype I] in
theorem step_insert (s : Finset (Col I X)) (i : I) (x : X) :
    SiteStep i (state s) (state (insert (i,x) s)) := by
  intro j hj
  exact state_congr fun a => by simp [hj]

namespace ScanLaw

def tie (r : Priority I) (k : Col I X) := toLex (k.2,r k.1)

omit [DecidableEq I] [Fintype X] [LinearOrder X] [OrderBot X] in
theorem tie_inj (r : Priority I) : Function.Injective (tie (X := X) r) := by
  intro k j h
  exact Prod.ext (r.injective (congrArg Prod.snd (toLex.injective h)))
    (congrArg Prod.fst (toLex.injective h))

variable (L : ScanLaw I X) (F : Frame I) (l : ℕ) (H : (I → X) → ℝ)

def profile (r : Priority I) (u : I → L.g.X) (k : Col I X) := L.score F l k.2 (r,k.1) u

theorem profile_ok (r : Priority I) (u : I → L.g.X) :
    Respects (L.profile F l r u) (tie r) := by
  intro i x y h
  apply key_lt.mpr
  exact ((L.score_anti F l (r,i) u) h.le).lt_or_eq.imp id (fun e => ⟨e,Prod.Lex.left _ _ h⟩)

def initial (x : X) (a : Anchor I) (u : I → L.g.X) :=
  prior (L.profile F l a.1 u) (tie a.1) (a.2,x)

def cost (x : X) : Field I L.g.X ℝ := fun a u =>
  delta (H ∘ state) (L.profile F l a.1 u) (tie a.1) (a.2,x)

theorem cost_eq (x : X) (a : Anchor I) (u : I → L.g.X) :
    L.cost F l H x a u =
      H (state (insert (a.2,x) (L.initial F l x a u))) - H (state (L.initial F l x a u)) := rfl

variable {F H} {k : ℕ} {D : ℝ}

theorem cost_bound (hc : LocalCost F H k D) (x : X) (a : Anchor I) (u : I → L.g.X) :
    |L.cost F l H x a u| ≤ D := hc.bounded _ _ _ (step_insert _ _ _)

theorem initial_local {a b : Anchor I} {e : Equiv.Perm I} (h : F.Link (k+l) a b e)
    {u v : I → L.g.X} (hu : ∀ i ∈ F.B (k+l) a.2, v (e i) = u i)
    (x : X) {i : I} (hi : i ∈ F.B k a.2) (y : X) :
    (e i,y) ∈ L.initial F l x b v ↔ (i,y) ∈ L.initial F l x a u := by
  have he := F.root h.1
  have hs : L.score F l y (a.1,i) u = L.score F l y (b.1,e i) v :=
    L.score_local F l y (h.sub le_rfl hi) (fun j hj => hu j (F.grow le_rfl hi hj))
  have hs' : L.score F l x a u = L.score F l x b v :=
    L.score_local F l x (h.mono (Nat.le_add_left ..))
      (fun j hj => hu j (F.subset (Nat.le_add_left ..) _ hj))
  have ht : b.1 (e i) < b.1 b.2 ↔ a.1 i < a.1 a.2 := by
    have h' := h.2 i (F.subset (Nat.le_add_right ..) _ hi) _ (F.center _ _)
    rwa [he] at h'
  simp only [initial,mem_prior,profile,tie,Prod.Lex.toLex_lt_toLex,hs,hs',ht]

theorem cost_local (hc : LocalCost F H k D) (x : X) : F.Local (k+l) (L.cost F l H x) := by
  intro a b e h u v hu
  rw [cost_eq,cost_eq]
  apply hc.invariant (h.mono (Nat.le_add_right ..)).1 _ _ _ _
    (step_insert _ _ _) (step_insert _ _ _)
  · exact fun i hi => state_congr (L.initial_local l h hu x hi)
  · intro i hi
    apply state_congr
    intro y
    have he : e i = b.2 ↔ i = a.2 := by rw [← F.root h.1]; exact e.injective.eq_iff
    simp only [mem_insert,Prod.mk.injEq,he,L.initial_local l h hu x hi]
variable (F H)

def linearPart (f : X → Field I L.g.X ℝ) (r : Priority I) (u : I → L.g.X) :=
  ∑ i, ∑ x, f x (r,i) u * L.cost F l H x (r,i) u

theorem lin_total (f : X → Field I L.g.X ℝ) :
    (Dist.uniform (Priority I)).E (fun r => (L.g.law.iid I).E (L.linearPart F l H f r)) =
      ∑ x, total L.g.law (fun a u => f x a u * L.cost F l H x a u) :=
  total_sums L.g.law (fun x a u => f x a u * L.cost F l H x a u)

theorem energy_le (h : Attractive H) :
    L.energy H ≤ H (state ∅) + ∑ x, total L.g.law
      (fun a u => L.hit x a u * L.cost F l H x a u) := by
  rw [← lin_total]
  unfold energy
  rw [← Dist.const (Dist.uniform (Priority I)) (H (state ∅)),← Dist.add]
  apply Dist.mono
  intro r
  rw [← Dist.const (L.g.law.iid I) (H (state ∅)),← Dist.add]
  apply Dist.mono
  intro u
  have he := Levels.linear H h (tie_inj r) (L.profile_ok F l r u) (L.Y r u)
  rw [Fintype.sum_prod_type] at he
  exact he

theorem sorted_energy_at (r : Priority I) (u : I → L.g.X) :
    (L.zGrid F l).law.E (fun z => H ((L.rule F l z).Y r u)) =
      H (state ∅) + L.linearPart F l H (L.score F l) r u := by
  let p := L.profile F l r u
  have cut_eq (z : (L.zGrid F l).X) : cut p z.val = row ((L.rule F l z).Y r u) := by
    ext k
    rw [mem_cut,mem_row]
    exact (L.quantile F l z (r,k.1) u k.2).symm
  have he (z : (L.zGrid F l).X) : H ((L.rule F l z).Y r u) =
      H (state ∅) + ∑ k : Col I X, (if z.val ≤ p k then (1:ℝ) else 0) *
        delta (H ∘ state) p (tie r) k := by
    have h := greedy_cut (H ∘ state) p (tie r) (tie_inj r) z.val
    rw [cut_eq,Function.comp_apply,state_row] at h
    exact h
  simp_rw [he]
  rw [Dist.add,Dist.const,Dist.sum,Fintype.sum_prod_type,linearPart]
  congr 1
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro x _
  rw [Dist.right,(L.zGrid F l).cdf (show p (i,x) ∈ _ from L.score_mem F l x (r,i) u)]
  rfl

theorem sorted_energy :
    (L.zGrid F l).law.E (fun z => (L.rule F l z).energy H) =
    H (state ∅) + ∑ x, total L.g.law (fun a u => L.score F l x a u * L.cost F l H x a u) := by
  rw [← lin_total]
  change (L.zGrid F l).law.E (fun z => (Dist.uniform (Priority I)).E
      (fun r => (L.g.law.iid I).E (fun u => H ((L.rule F l z).Y r u)))) = _
  rw [Dist.swap,← Dist.const (Dist.uniform (Priority I)) (H (state ∅)),← Dist.add]
  apply Dist.eq
  intro r
  rw [Dist.swap,← Dist.const (L.g.law.iid I) (H (state ∅)),← Dist.add]
  exact Dist.eq _ fun u => L.sorted_energy_at F l H r u

def budget := ∑ x, F.variance L.g.law l (L.hit x)

theorem budget_bound :
    L.budget F l ∈ Set.Icc (0:ℝ) ((Fintype.card X:ℝ) * Fintype.card I) := by
  refine ⟨sum_nonneg fun x _ => F.variance_nn _ l _,?_⟩
  exact (sum_le_sum (s := univ) (fun x _ =>
    F.variance_le L.g.law l _ (L.hit_bounds x))).trans_eq (by simp)

variable {H F}
theorem one_scale (hc : LocalCost F H k D) (h : Attractive H) {c : ℝ} (hpos : 0 < c) :
    L.energy H - (L.zGrid F l).law.E (fun z => (L.rule F l z).energy H) ≤
      c * (L.budget F (k+l) - L.budget F l) +
        (Fintype.card X:ℝ) * Fintype.card I * (D^2 / c) := by
  rw [sorted_energy]
  refine (sub_le_sub (L.energy_le F l H h) le_rfl).trans ?_
  rw [add_sub_add_left_eq_sub, ← sum_sub_distrib]
  refine (sum_le_sum fun x _ => F.loss L.g.law _ _ (Nat.le_add_left l k)
    (L.cost_local l hc x) (L.cost_bound l hc x) hpos).trans_eq ?_
  rw [sum_add_distrib,← mul_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
  unfold budget
  ring

end ScanLaw
end
end Bethe
