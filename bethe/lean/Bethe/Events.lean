module
public import Bethe.LayoutForest

@[expose] public section
namespace Bethe.CM
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Bethe.GW

theorem finite_cover {I X : Type} [Countable I] [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {S : Set X} (A : I → Set X) (h : S ⊆ ⋃ i, A i)
    {b : ℝ} (hb : b < μ.real S) : ∃ U : Finset I, b < ∑ i ∈ U, μ.real (A i) := by
  let F (U : Finset I) := ⋃ i ∈ U, A i
  have hm : Monotone F := by
    intro U V huv x hx
    obtain ⟨i,hi,he⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨i,huv hi,he⟩
  have he : S ⊆ ⋃ U, F U := by
    intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (h hx)
    exact Set.mem_iUnion.mpr ⟨{i},Set.mem_iUnion₂.mpr ⟨i,mem_singleton_self _,hi⟩⟩
  have hl : Tendsto (fun U => μ.real (F U)) atTop (𝓝 (μ.real (⋃ U, F U))) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iUnion_atTop hm)
  obtain ⟨U,hu⟩ := (hl.eventually_const_lt (hb.trans_le (measureReal_mono he))).exists
  exact ⟨U,hu.trans_le (measureReal_biUnion_finset_le U A)⟩

namespace Empirical
variable {C : ℕ → Config} {W c : ℝ} {D : Data W} [D.Positive] (h : Empirical C D)
    (K : Fields D) (P : Paint) (r : ℕ)

include h

theorem lower_probability {S : Set (Env W)} {L : ∀ n, Set ((C n).Pair W)}
    (he : ∀ (A : Pattern r) y, y ∈ A.cylinder P W → y ∈ S →
      ∀ n, A.occurs P (C n) W ⊆ L n)
    {b : ℝ} (hb : b < (field D).real S) :
    ∀ᶠ n in atTop, b < ((C n).pairLaw K).real (L n) := by
  let I := {A : Pattern r // ∃ y ∈ A.cylinder P W, y ∈ S}
  let F (i : I) := i.val.cylinder P W
  have hv : S ⊆ ⋃ i, F i := by
    intro y hy
    obtain ⟨A,hA⟩ := Pattern.cover P r y
    exact Set.mem_iUnion.mpr ⟨⟨A,y,hA,hy⟩,hA⟩
  obtain ⟨U,hu⟩ := finite_cover _ F hv hb
  have ht : Tendsto (fun n => ∑ i ∈ U, i.val.budget K P (C n)) atTop
      (𝓝 (∑ i ∈ U, (field D).real (F i))) :=
    tendsto_finsetSum U fun i _ => by unfold F; rw [Pattern.probability _ K];exact h.budget _ _ _
  filter_upwards [h.many,ht.eventually_const_lt hu] with n hn h₁
  let G (i : I) := i.val.occurs P (C n) W
  have hd : (U : Set I).PairwiseDisjoint G :=
    fun i _ j _ hij => i.val.exclusive P (Subtype.val_injective.ne hij) (C n) W
  have hg : (⋃ i ∈ U, G i) ⊆ L n := by
    refine Set.iUnion_subset fun i => Set.iUnion_subset fun _ => ?_
    obtain ⟨y,hy,hs⟩ := i.property
    exact he i.val y hy hs n
  refine h₁.trans_le ((sum_le_sum (fun i _ => i.val.lower K P _ hn)).trans ?_)
  rw [← measureReal_biUnion_finset hd (fun i _ => i.val.occurs_meas ..)]
  exact measureReal_mono hg

theorem probabilities {S : Set (Env W)} {L : ∀ n, Set ((C n).Pair W)}
    (hs : MeasurableSet S) (hl : ∀ n, MeasurableSet (L n))
    (he : ∀ (A : Pattern r) y, y ∈ A.cylinder P W →
      ∀ n z, z ∈ A.occurs P (C n) W → (y ∈ S ↔ z ∈ L n)) :
    Tendsto (fun n => ((C n).pairLaw K).real (L n)) atTop (𝓝 ((field D).real S)) := by
  refine tendsto_order.mpr ⟨fun _ hb =>
    h.lower_probability K P r (fun A y hy hs n z hz => (he A y hy n z hz).mp hs) hb,?_⟩
  intro b hb
  have hh : 1-b < (field D).real Sᶜ := by rw [measureReal_compl hs,probReal_univ];linarith
  filter_upwards [h.lower_probability K P r (L:=fun n => (L n)ᶜ) (fun A y hy hs n z hz =>
    (he A y hy n z hz).not.mp hs) hh] with n hn
  rw [measureReal_compl (hl n),probReal_univ] at hn
  linarith

end Empirical
end
end Bethe.CM
