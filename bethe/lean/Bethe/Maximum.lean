module
public import Bethe.Continuous
public import Bethe.TreeBound

@[expose] public section
namespace Bethe.Model
noncomputable section
open Finset Real Graph Filter Topology
open scoped Classical

variable {G : Graph} (M : Model G) {F H A B D : Finset G.E} {e f : G.E} {i : G.V}

def domain : Set (G.V → ℝ) := Set.Icc (fun _ => floorProb M.c) (fun _ => 1)

theorem trial_iff {x : G.V → ℝ} : x ∈ M.domain ↔ Trial (G:=G) M.c x :=
  ⟨fun h i => ⟨h.1 i,h.2 i⟩,fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩⟩

def Optimizer (x : G.V → ℝ) := Trial (G:=G) M.c x ∧ G.value M.c M.b M.w x = M.bethe

theorem value_continuous : ContinuousOn (G.value M.c M.b M.w) M.domain := by
  intro x hx
  have ht := M.trial_iff.mp hx
  let l := 𝓝[M.domain] x
  have tx (i : G.V) : Tendsto (fun y => y i) l (𝓝 (x i)) :=
    ((continuous_apply i).tendsto x).mono_left nhdsWithin_le_nhds
  have h1 : Continuous (G.bulk M.c M.b) := by
    unfold bulk site h
    fun_prop
  have h2 (e : G.E) : Tendsto (fun y => K M.c (M.w e) (y (G.left e)) (y (G.right e))) l
      (𝓝 (K M.c (M.w e) (x (G.left e)) (x (G.right e)))) := by
    apply tendsto_K M.hc (M.hw e) ((ht _).unit M.hc) ((ht _).unit M.hc) tendsto_const_nhds
      (tx _) (tx _)
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact ⟨M.hw e,((M.trial_iff.mp hy) _).unit M.hc,((M.trial_iff.mp hy) _).unit M.hc⟩
  exact (((h1.tendsto x).mono_left nhdsWithin_le_nhds).add
    (tendsto_finsetSum univ fun e _ => h2 e)).div_const G.n

theorem maximum : ∃ x, M.Optimizer x := by
  have hn : M.domain.Nonempty := ⟨fun _ => 1,M.trial_iff.mpr (fun _ => one_allowed M.hc)⟩
  obtain ⟨x,hx,hm⟩ := (show IsCompact M.domain from isCompact_Icc).exists_isMaxOn hn M.value_continuous
  have ht := M.trial_iff.mp hx
  exact ⟨x,ht,le_antisymm (le_B M.hc M.hb M.hw ht)
    (B_le M.hc fun _ h => hm (M.trial_iff.mpr h))⟩

variable {M} {x : G.V → ℝ}

theorem Optimizer.max (hx : M.Optimizer x) {y : G.V → ℝ} (hy : Trial (G:=G) M.c y) :
    G.value M.c M.b M.w y ≤ G.value M.c M.b M.w x :=
  (le_B M.hc M.hb M.hw hy).trans_eq hx.2.symm

theorem Optimizer.raw_max (hx : M.Optimizer x) {y : G.V → ℝ} (hy : Trial (G:=G) M.c y) :
    G.bulk M.c M.b y + (∑ e, K M.c (M.w e) (y (G.left e)) (y (G.right e))) ≤
    G.bulk M.c M.b x + ∑ e, K M.c (M.w e) (x (G.left e)) (x (G.right e)) :=
  (div_le_div_iff_of_pos_right G.n_pos).mp (hx.max hy)

end
end Bethe.Model
