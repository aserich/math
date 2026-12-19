module
public import Occupy.Girth

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
variable {r s k a b n m d j i : ℕ} {u x y z c t : ℝ}
variable {A : Batch r s d}
variable {L l : ℕ}

open scoped Classical
variable {e : Ports n d ≃ Ports m k}

def toNode (e : Ports n d ≃ Ports m k) (i : Fin n) (x : Fin d) := (e (i,x)).1
def Simple (e : Ports n d ≃ Ports m k) := ∀ i, Function.Injective (toNode e i)
def simples (A : Batch r s d) := univ.filter (Simple : Wire A → Prop)

theorem Simple.reverse (h : Simple e) : Simple e.symm := by
  intro i x y hxy
  let a := e.symm (i,x)
  let b := e.symm (i,y)
  have he : a.1 = b.1 := hxy
  have ha : toNode e a.1 a.2 = i := by simp [toNode,a]
  have hb : toNode e b.1 b.2 = i := by simp [toNode,b]
  rw [← he] at hb
  have eq := Prod.ext he (h _ (ha.trans hb.symm))
  exact congrArg Prod.snd (e.symm.injective eq)

theorem Simple.no (h : Simple e) : NoCycles 1 e := by
  intro R hr ha
  obtain ⟨hc,hl⟩ := in_short.mp hr
  have hx := hc.pos
  rw [show spanLen R = 1 by omega] at hc
  obtain ⟨X,H,rfl⟩ := hc.rep
  have hg : toNode e (X.v 0) (X.x 0) = X.u 0 := congrArg Prod.fst (ha _ (X.out_mem 0))
  have hb : toNode e (X.v (0+1)) (X.y (0+1)) = X.u 0 :=
    congrArg Prod.fst (ha _ (X.back_mem 0))
  rw [Subsingleton.elim (0+1:ZMod 1) 0] at hb
  exact H.hv 0 (h _ (hg.trans hb.symm))

theorem NoCycles.isSimple (h : NoCycles 1 e) : Simple e := by
  intro i x y he
  by_contra hn
  let a := e (i,x)
  let b := e (i,y)
  have hg : a.1 = b.1 := he
  have hw : a.2 ≠ b.2 := fun hw => hn (congrArg Prod.snd (e.injective (Prod.ext hg hw)))
  let X : Rep n d m k 1 := fun _ => ((i,x,y),(a.1,a.2,b.2))
  have H : X.Sane := ⟨fun _ _ _ => Subsingleton.elim _ _,fun _ _ _ => Subsingleton.elim _ _,
    fun _ => hn,fun _ => hw⟩
  apply h _ (in_short.mpr (H.circuit.short_iff.mpr le_rfl))
  intro p hp
  obtain ⟨j,rfl|rfl⟩ := Rep.mem_edges.mp hp
  · rfl
  · change b = (a.1,b.2)
    rw [hg]

theorem simple_iff : Simple e ↔ NoCycles 1 e := ⟨Simple.no,NoCycles.isSimple⟩

theorem simple_limit (P : Params r s d) :
    Tendsto (fun X => prob (univ : Finset (Wire X)) (fun e => e ∈ simples X))
      (large r s d) (𝓝 (noRate d (r+s) 1)) :=
  (no_limit P 1).congr fun _ => prob_congr fun _ _ => by simp [simples,simple_iff]

theorem many_simple (P : Params r s d) :
    ∀ᶠ X in large r s d, (simples X).Nonempty := by
  filter_upwards [(simple_limit P).eventually (lt_mem_nhds (exp_pos _))] with X h
  by_contra hg
  rw [not_nonempty_iff_eq_empty] at hg
  simp [hg,prob,av] at h

theorem pass_simple (P : Params r s d) (p : ∀ X : Batch r s d, Wire X → Prop)
    (h : Tendsto (fun X => prob univ (p X)) (large r s d) (𝓝 0)) :
    Tendsto (fun X => prob (simples X) (p X)) (large r s d) (𝓝 0) := by
  have hp : 0 < noRate d (r+s) 1 := exp_pos _
  have g := h.div (simple_limit P) hp.ne'
  rw [zero_div] at g
  refine squeeze_zero' (Eventually.of_forall fun _ => prob_nn _ _) ?_ g
  filter_upwards [(simple_limit P).eventually (lt_mem_nhds hp)] with X he
  exact (le_div_iff₀ he).mpr (prob_submodel (subset_univ (simples X)) (p X))
end
end Occupy
