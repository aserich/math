module
public import Profiles.Residual

@[expose] public section
namespace Profiles
open Real Finset Filter Topology
noncomputable section
open Sockets Selection
variable {X Y I J A B T U S Q : Type} {a b c d : ℝ} {k m n : ℕ}
variable [Fintype Q]
variable [DecidableEq T] [Nonempty Q]
variable [Fintype T]
namespace Population
variable (P : Population T Q b)

def selects (x : T → Trial Q) := P.update x = x ∧ ∀ y, P.below y → P.score y ≤ P.score x

omit [Fintype T] in
theorem selects.opt {P : Population T Q b} {x} (h : P.selects x) : P.optimum x := by
  refine ⟨h.1,fun y hy => h.2 y ?_⟩
  intro l
  rw [hy]
  exact Below.refl _

omit [Fintype T] in
theorem unique_value {P : Population T Q b} {x y}
    (h : P.optimum x) (g : P.optimum y) (q : Quantity) : P.value q x = P.value q y := by
  have he := le_antisymm (g.2 x h.1) (h.2 y g.1)
  cases q <;> simp only [value,he]

/-- Every cluster point of the chosen rational optima is optimal.
    The inequality holds against all downward comparable trials. -/
theorem cluster {x : ℕ → T → Trial Q} (h : ∀ n, (P.rounded n).selects (x n))
    {L : Filter ℕ} [L.NeBot] (hl : L ≤ atTop) {w : T → Trial Q}
    (hx : Tendsto x L (𝓝 w)) : P.selects w := by
  have he := (P.rounded_conv.mono_left hl).prodMk_nhds hx
  have h1 := (varying_update continuous_fst continuous_snd).continuousAt.tendsto.comp he
  have h2 := (varying_score continuous_fst continuous_snd).continuousAt.tendsto.comp he
  refine ⟨tendsto_nhds_unique (h1.congr' (.of_forall fun i => (h i).1)) hx,?_⟩
  intro y hy
  have h3 := (varying_score (s := id) (x := fun _ => y) continuous_id
    continuous_const).continuousAt.tendsto.comp (P.rounded_conv.mono_left hl)
  exact le_of_tendsto_of_tendsto' h3 h2 fun n => (h n).2 y fun l =>
    (P.included n y l).trans (hy l)

theorem rational (n : ℕ) :
    ∃ B : Packet T Q b, ∃ ht : B.active, B.pop P.ge ht (scale_pos n) = P.rounded n ∧
      ∃ x, (P.rounded n).selects x ∧
      ∀ q, Tendsto (fun m => B.cost q m / m / scale n) atTop
        (𝓝 ((P.rounded n).value q x)) := by
  obtain ⟨B,hB,he⟩ := P.realize n (P.residual n)
  refine ⟨B,hB,he,?_⟩
  rw [rounded,← he]
  obtain ⟨x,hx,hs,hh⟩ := B.limits P.ge hB (scale_pos n)
  exact ⟨x,⟨hx,hs⟩,hh⟩

theorem attained : ∃ w, P.selects w := by
  have ho (n) : ∃ x, (P.rounded n).selects x := by
    obtain ⟨_,_,_,x,hx,_⟩ := P.rational n
    exact ⟨x,hx⟩
  choose x h using ho
  let L : Ultrafilter ℕ := Ultrafilter.of atTop
  exact ⟨(L.map x).lim,P.cluster h (L := L) (Ultrafilter.of_le _)
    (show Tendsto x L _ from (L.map x).le_nhds_lim)⟩

theorem selection_limit {x : ℕ → T → Trial Q} (h : ∀ n, (P.rounded n).selects (x n))
    {w : T → Trial Q} (hw : P.optimum w) (q : Quantity) :
    Tendsto (fun n => (P.rounded n).value q (x n)) atTop (𝓝 (P.value q w)) := by
  refine (tendsto_iff_ultrafilter _ _ _).mpr ?_
  intro L hl
  have hx : Tendsto x L (𝓝 (L.map x).lim) := (L.map x).le_nhds_lim
  have hu := P.rounded_conv.mono_left hl
  have hv := (varying_score continuous_fst continuous_snd).continuousAt.tendsto.comp (hu.prodMk_nhds hx)
  rw [← unique_value (P.cluster h hl hx).opt hw]
  cases q
  · exact hv
  · exact (conditional_ct.continuousAt.tendsto.comp hu).sub hv

end Population

end
end Profiles

