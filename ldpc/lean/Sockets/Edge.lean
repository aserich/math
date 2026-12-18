module
public import Sockets.Incoming

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {k : ℕ} {a b d t : ℝ} {K : Rate (Config Q k)}
  {L : Rate Q} {p q : Dist Q} {u : Fin k → Dist Q} {i j : Fin k}
  {μ ν : Fin k → Trial Q} {ρ σ : Trial Q} {X : Type} [TopologicalSpace X]

def edgeLine (K : Rate (Config Q k)) (μ ν : Fin k → Trial Q) :=
  ∑ i, av (ν i) (gain (message K μ i))

theorem edgeLine_self (l : Chan K b) (μ : Fin k → Trial Q) :
    edgeLine K μ μ = k * H K μ := by
  simp only [edgeLine,message_self l,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem H_replace (l : Chan K b) (μ : Fin k → Trial Q) (i : Fin k) (ρ : Trial Q) :
    H K (Function.update μ i ρ) = av ρ (gain (message K μ i)) := by
  have he : (fun j => av (Function.update μ i ρ j)) =
      Function.update (fun j => av (μ j)) i (av ρ) := by
    funext j
    by_cases h : j = i
    · simp [h]
    simp [h]
  rw [message_gain l]
  unfold H inputs
  rw [he,tensor_update (fun j => av_mean (μ j)) (av_mean ρ) (edge_ct l.toRegular)]

def Ordered {J : Type} (μ ν : J → Trial Q) := ∀ j, Below (μ j) (ν j)
def Either {J : Type} (μ ν : J → Trial Q) := Ordered μ ν ∨ Ordered ν μ

theorem H_tangent (l : Chan K b) (ho : Either μ ν) :
    edgeLine K μ ν - k * H K μ ≤ H K ν - H K μ := by
  rw [← edgeLine_self l]
  unfold edgeLine
  rw [← sum_sub_distrib]
  let c := fun i => av (ν i) (gain (message K μ i)) - av (μ i) (gain (message K μ i))
  have hx (s : Finset (Fin k)) (i : Fin k) (hi : i ∉ s) :
      c i ≤ H K (Function.update (patch μ ν s) i (ν i)) - H K (patch μ ν s) := by
    rw [H_replace l,← message_self l (patch μ ν s) i,patch_mem μ ν hi]
    have h := (message_chan l μ i).toRegular
    have r := (message_chan l (patch μ ν s) i).toRegular
    unfold c
    rcases ho with ho|ho
    · have h' (j) : Below (μ j) (patch μ ν s j) := by
        unfold patch
        split
        · exact ho j
        exact Below.refl _
      linarith [(message_mono l h' i).av_gain h r (ho i)]
    have h' (j) : Below (patch μ ν s j) (μ j) := by
      unfold patch
      split
      · exact ho j
      exact Below.refl _
    linarith [(message_mono l h' i).av_gain r h (ho i)]
  simpa only [patch_all] using patch_lower μ ν (H K) c hx univ

theorem H_change (l : Chan K b) (μ ν : Fin k → Trial Q) (c : Fin k → ℝ)
    (h : ∀ i u, av (μ i) (gain (testAt K u i)) ≤ av (ν i) (gain (testAt K u i)) + c i) :
    H K μ ≤ H K ν + ∑ i, c i := by
  have hx (s : Finset (Fin k)) (i : Fin k) (hi : i ∉ s) :
      -c i ≤ H K (Function.update (patch μ ν s) i (ν i)) - H K (patch μ ν s) := by
    rw [H_replace l,← message_self l (patch μ ν s) i,patch_mem μ ν hi,
      message_gain l,message_gain l]
    have hc (ρ : Trial Q) : Continuous fun u => av ρ (fun p => edge K (Function.update u i p)) :=
      (av_rules ρ).refresh_ct (edge_ct l.toRegular) i
    have hm := inputs_mean (patch μ ν s)
    rw [← hm.sub (hc (ν i)) (hc (μ i)), ← hm.const (-c i)]
    refine hm.mono continuous_const ((hc (ν i)).sub (hc (μ i))) fun u => ?_
    simp only [testAt_gain]
    linarith [h i u]
  have hh := patch_lower μ ν (H K) (fun i => -c i) hx univ
  rw [patch_all,sum_neg_distrib] at hh
  linarith
end
end Sockets

