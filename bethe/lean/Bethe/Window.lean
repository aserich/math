module
public import Bethe.SmallMass

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

namespace Graph
variable {G : Graph} {A B F : Finset G.E} {e f : G.E} {v u z : G.V}
  {S T : Finset G.V} {r s d g : ℕ}


theorem small_components (h : ∀ e ∈ G.inner (G.ball v r), e ∈ F ↔ e ∈ A)
    (hF : (G.comp F v).card ≤ r) : G.comp A v ⊆ G.comp F v := by
  intro u hu
  apply mem_comp.mpr
  apply ((mem_comp.mp hu).closed (S:=G.conn F v) ?_).mp (.refl _)
  intro e he
  cases r with
  | zero => have := comp_pos F v;omega
  | succ r =>
    constructor
    · intro hl
      have hh := comp_close hl hF
      exact hl.trans (.edge ((h _ (mem_inner.mpr ⟨mem_ball.mpr (hh.mono (Nat.le_succ _)),
        mem_ball.mpr (hh.hop (adjacent _))⟩)).mpr he))
    intro hr
    have hh := comp_close hr hF
    exact hr.trans (conn.edge ((h _ (mem_inner.mpr ⟨mem_ball.mpr
      (hh.hop (adj_symm _ _ (adjacent _))),mem_ball.mpr (hh.mono (Nat.le_succ _))⟩)).mpr he)).symm

end Graph

namespace Model
open Graph
variable {G : Graph} (M : Model G) {F H A B D : Finset G.E} {e f : G.E} {i : G.V}

variable {v u : G.V} {r R l : ℕ} {η : ℝ}

variable {S : Finset G.V} {a : G.Dart} {k : ℕ}


def totalField (F : Finset G.E) (v : G.V) := ∑ x ∈ G.comp F v, M.b x
def piecewise (c : ℝ) (F : Finset G.E) (v : G.V) :=
  ((G.comp F v).card:ℝ)⁻¹ * remnant c (M.totalField F v)

theorem grove_window (h : G.Forest (G.ball v k)) (F : Finset G.E) :
    ((M.grove F).count k v < k ↔ (G.comp F v).card < k) ∧
    ((G.comp F v).card < k → (M.grove F).count k v = (G.comp F v).card ∧
      ((M.grove F).load k v).toReal = M.totalField F v) := by
  let A := F ∩ G.inner (G.ball v k)
  have he (e) (he : e ∈ G.inner (G.ball v k)) : e ∈ F ↔ e ∈ A :=
    ⟨fun he' => mem_inter.mpr ⟨he',he⟩,fun h => (mem_inter.mp h).1⟩
  have ha : A ⊆ G.inner (G.ball v k) := inter_subset_right
  have hf : A ⊆ F := inter_subset_left
  have eq (hl : (G.comp A v).card < k) : G.comp F v = G.comp A v :=
    Subset.antisymm (small_components (fun a h => (he a h).symm) hl.le) (comp_mono _ hf)
  have hi : (G.comp A v).card < k ↔ (G.comp F v).card < k :=
    ⟨fun hl => (eq hl).symm ▸ hl,fun hl => (card_le_card (comp_mono _ hf)).trans_lt hl⟩
  have ht : (M.grove A).count k v < k ↔ (G.comp A v).card < k := by
    erw [Bethe.Tree.short_iff,M.grove_size h ha,Nat.cast_lt]
  have hc : (M.grove F).count k v = (M.grove A).count k v :=
    M.grove_ball (fun _ => 1) he
  refine ⟨by rw [hc,ht,hi],fun hl => ?_⟩
  have hh := hi.mpr hl
  have h₀ := ht.mpr hh
  have hx : (M.grove F).load k v = (M.grove A).load k v :=
    M.grove_ball (fun v => ENNReal.ofReal (M.b v)) he
  erw [hc,hx,totalField,eq hh]
  exact ⟨((M.grove A).short_ball _ h₀).trans (M.grove_size h ha _),
    (congrArg ENNReal.toReal ((M.grove A).short_ball _ h₀)).trans (M.grove_field h ha _)⟩

theorem grove_bonus (h : G.Forest (G.ball v k)) (F : Finset G.E) (c : ℝ) :
    (M.grove F).localBonus c k v =
      if (G.comp F v).card < k then M.piecewise c F v else 0 := by
  obtain ⟨he,hs⟩ := M.grove_window h F
  erw [Bethe.Tree.localBonus]
  refine if_ctx_congr he (fun hl => ?_) (fun _ => rfl)
  erw [(hs hl).1,(hs hl).2,ENNReal.toReal_natCast];rfl

theorem piecewise_bounds {c : ℝ} (hc : 0 < c) (F : Finset G.E) (v : G.V) :
    M.piecewise c F v ∈ Set.Icc (0:ℝ) (((G.comp F v).card:ℝ)⁻¹ * log (1+c)) := by
  have hh := remnant_bounds hc (x:=M.totalField F v) (sum_nonneg fun x _ => M.hb x)
  exact ⟨mul_nonneg (by positivity) hh.1,mul_le_mul_of_nonneg_left hh.2 (by positivity)⟩

theorem grove_error (h : G.Forest (G.ball v k)) (F : Finset G.E) {c : ℝ}
    (hc : 0 < c) (hk : 0 < k) :
    (M.grove F).localBonus c k v ≤ M.piecewise c F v ∧
    M.piecewise c F v ≤ (M.grove F).localBonus c k v + log (1+c)/k := by
  have hl := log_nonneg (show 1 ≤ 1+c by linarith)
  erw [M.grove_bonus h]
  split
  · exact ⟨le_rfl,le_add_of_nonneg_right (by positivity)⟩
  next he =>
    rw [zero_add,div_eq_inv_mul]
    exact ⟨(M.piecewise_bounds hc F v).1,(M.piecewise_bounds hc F v).2.trans
      (mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (by exact_mod_cast not_lt.mp he)) hl)⟩

end Model
end
end Bethe
