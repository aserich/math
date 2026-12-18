module
public import UE.Categories

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {k n m l j T : ℕ}
  {a b c t r p s ε δ γ : ℝ} {S : Finset V} {x y : Table V m k}
variable {C A : Type} [Fintype C] [DecidableEq C] [Fintype A] [DecidableEq A]
  {z : V → A} {d : Market k} {r' : Link m k → C} {P : Fin m → Row A k → Prop}

open scoped Classical

def valid (P : Fin m → Row A k → Prop) (x : Table V m k) (z : V → A) :=
  ∀ e, P e (z ∘ x e)

def colored (x : Table V m k) (c : Link m k → C) (z : V → A) :=
  leftLabel (flat x) c z

def across (x : Table V m k) (z : V → A) (g : Switch m k) : Table A m k :=
  fun e => z ∘ shuffle x g e

omit [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] [Fintype A] [DecidableEq A] in
theorem agree_color (x : Table V m k) (c : Link m k → C) (z : V → A)
    (g : Match c c) (i) :
    colored x c z (g.val i) = rightLabel c (across x z g.val) i :=
  Prod.ext (g.property i) rfl

omit [Fintype V] [DecidableEq V] [DecidableEq A] [DecidableEq C] in
theorem right_mem {h : C × A → ℕ} (g : Match r' r')
    (hh : Counts (colored x r' z) h) (hg : valid P (shuffle x g.val) z) :
    across x z g.val ∈ rightSet r' P h := by
  simp only [rightSet,mem_filter,mem_univ,true_and]
  refine ⟨hg,?_⟩
  intro f
  rw [← hh f,← g.val.sum_comp (fun i => f (colored x r' z i))]
  simp_rw [agree_color]

omit [Fintype V] [DecidableEq V] in
theorem valid_chance {h : C × A → ℕ}
    (hh : Counts (colored x r' z) h) (P : Fin m → Row A k → Prop) :
    chance (orbit r') (fun g => valid P (shuffle x g.val) z) ≤
    ∑ y : ↥(rightSet r' P h),
      (Fintype.card (Match (rightLabel r' y.val) (colored x r' z)):ℝ) /
       Fintype.card (Match r' r') := by
  classical
  let G := {g : Match r' r' // valid P (shuffle x g.val) z}
  let H := Σ y : ↥(rightSet r' P h), Match (rightLabel r' y.val) (colored x r' z)
  let f (g : G) : H :=
    ⟨⟨across x z g.val.val, right_mem g.val hh g.property⟩,g.val.val,agree_color x r' z g.val⟩
  have hf : Function.Injective f := by
    intro g i he
    exact Subtype.ext (Subtype.ext (congrArg (fun y : H => y.2.val) he))
  rw [chance,orbit_E,mask_count,← Finset.sum_div,← Nat.cast_sum,← Fintype.card_sigma]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
    (Fintype.card_le_of_injective f hf)) (by positivity)

def profile (x : Table V m k) (c : Link m k → C) (z : V → A) :=
  (bin z, bin (colored x c z))

theorem profile_left {u : V → A} (h : profile x r' u = profile x r' z) :
    u ∈ leftSet (flat x) r' (hist z) (hist (colored x r' z)) := by
  rw [← hist_bin (congrArg Prod.fst h),← hist_bin (congrArg Prod.snd h)]
  exact mem_filter.mpr ⟨mem_univ _, hist_counts u,hist_counts (colored x r' u)⟩

theorem profile_sum (c : Link m k → C) (x : Table V m k)
    (z : V → A) (P : Fin m → Row A k → Prop) :
    (∑ u ∈ univ.filter (fun u => profile x c u = profile x c z),
      chance (orbit c) fun g => valid P (shuffle x g.val) u) ≤
    contribution (flat x) c c P (hist z) (hist (colored x c z)) := by
  let B := leftSet (flat x) c (hist z) (hist (colored x c z))
  let F (u) := chance (orbit c) fun g => valid P (shuffle x g.val) u
  have hs : univ.filter (fun u => profile x c u = profile x c z) ⊆ B :=
    fun u hu => profile_left (mem_filter.mp hu).2
  refine le_trans (sum_le_sum_of_subset_of_nonneg (f := F)
    hs (fun _ _ _ => chance_nn _ _)) ?_
  rw [← B.sum_attach]
  unfold contribution
  apply sum_le_sum
  intro u _
  exact valid_chance (x := x) (r' := c) (z := u.val)
    (mem_filter.mp u.property).2.2 P

end
end UE

