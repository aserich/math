module
public import Optimizers.Separation
public import Selection.Convergence

@[expose] public section
namespace Selection.Optimizers
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Dist Q}
  {W : (Fin k → Q) → ℝ} {L K : Rate Q} {μ ν : Trial Q} {v : Q → ℝ}
variable {N m : ℕ} {h δ s ε T z r opt : ℝ} {Ψ : Statistic Q}
variable {J : Type} [Fintype J] {V : J → Q → ℝ}

/-- The actual ordered-tuple graph limit. We use this only for nonnegative times. -/
def profile (p : Dist Q) (W : Config Q k → ℝ) (t : ℝ) :=
  limUnder atTop (Statement.graph p W t)

def Attains (p : Dist Q) (W : Config Q k → ℝ) (t : ℝ) (μ : Trial Q) :=
  Best p W t (profile p W t) μ

theorem fixed_response (H : Window W a b) (ht : 0 ≤ t) (p : Dist Q) (μ : Trial Q) :
    Statement.fixed p W t μ ↔ response p W t 0 μ = μ := by
  unfold Statement.fixed Statement.inbox Statement.poisson
  simp only [Statement.draws_eq]
  exact fixed_iff H.bound H.one ht

theorem value_J (p : Dist Q) (W : Config Q k → ℝ) (t : ℝ) (μ : Trial Q) :
    Statement.J p W t μ = value p W t 0 μ := by
  unfold Statement.J Statement.inbox Statement.poisson
  rw [value_zero]
  simp only [Statement.draws_eq]
  rfl

theorem optimum (H : Window W a b) (ht : 0 ≤ t) (p : Dist Q) :
    Optimum p W t 0 (profile p W t) ∧
    Tendsto (Statement.graph p W t) atTop (𝓝 (profile p W t)) := by
  obtain ⟨μ,h,hg,hl⟩ := Statement.selection p W t (fun i => (H.bound i).1) ht
  have he : profile p W t = Statement.J p W t μ := hl.limUnder_eq
  rw [he]
  refine ⟨⟨μ,(fixed_response H ht _ _).mp h,(value_J _ _ _ _).symm,fun ν hn => ?_⟩,hl⟩
  rw [← value_J]
  exact hg ν ((fixed_response H ht _ _).2 hn)

theorem attains_iff (H : Window W a b) (ht : 0 ≤ t) (p : Dist Q) (μ : Trial Q) :
    Attains p W t μ ↔ (Statement.fixed p W t μ ∧ ∀ ν, Statement.fixed p W t ν →
      Statement.J p W t ν ≤ Statement.J p W t μ) := by
  have h := (optimum H ht p).1
  simp only [fixed_response H ht,value_J,Attains,Best]
  refine ⟨fun hm => ⟨hm.1,fun _ hn => (h.le hn).trans_eq hm.2.symm⟩,fun hm => ⟨hm.1,?_⟩⟩
  refine le_antisymm (h.le hm.1) ?_
  obtain ⟨ν,hf,he,_⟩ := h
  exact he.symm.trans_le (hm.2 ν hf)

theorem tangent (H : Window W a b) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hm : Attains p W t μ) :
    profile p W t + (s-t)*energy W μ ≤ profile p W s := by
  have hv := (optimum H hs p).1
  have l : Valid (0:Rate Q) b := Valid.zero H.one
  rcases _root_.le_total t s with h|h
  · have u := messages_valid H.one H.bound ht μ
    have w := messages_valid H.one H.bound (sub_nonneg.mpr h) μ
    have e := hm.1
    rw [response,zero_add] at e
    have hf := u.below_add w p
    have hg := (u.cost_add_bounds w p).1
    rw [← messages_add,add_sub_cancel,e] at hf
    rw [e,av_self_gain,← messages_add,add_sub_cancel] at hg
    have hu := hv.comparable l H.bound hs (μ:=μ) (Or.inl (by rwa [response,zero_add]))
    have he := hm.2
    rw [value,zero_add] at he hu
    linarith
  · obtain ⟨ν,he,hg⟩ := backward_support l H.bound (sub_nonneg.mpr h)
      (sub_le_self t hs) hm.1
    rw [sub_sub_cancel] at he hg
    linarith [hv.le he,hm.2]

end
end Selection.Optimizers
