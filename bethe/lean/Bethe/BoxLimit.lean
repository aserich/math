module
public import Bethe.ScanLimit

@[expose] public section
namespace Bethe.Tree.Box
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Labels
variable {T S : Tree} {v : T.V} {u : S.V} {i j r k s : ℕ} {P : Paint} {Q : Palette}
  {c W δ : ℝ} {d : ℕ}

variable {L ε : ℝ} (h : T.Box Q d W L)


include h
theorem test (hc : 0 < c) (h0 : Q.eval 0 = 0) (k s : ℕ) (hδ : 0 < δ) :
    ∃ (G : Graph) (M : Model G), M.c = c ∧ M.unroll.Box Q d W L ∧ G.bounded d ∧ G.Clean (s+k+1) ∧
      (∀ e, 0 < M.w e ∧ |log (M.w e)| ≤ L) ∧
      |M.pressure - T.bethe c| < δ ∧
      ∀ B : Plan, B.r = s → |B.score M.unroll M.c k - B.score T c k| ≤ δ := by
  let C := Plan.bound c d W L
  have hn := Plan.bound_nn hc d h.bounded.1 h.log_nn
  have ht : 1 ≤ C+1 := by unfold C;linarith
  have hp : 0 < C+1 := by linarith
  obtain ⟨G,M,n,hm,hp',hd,hg,hr,hw,hf⟩ :=
    finite_test hc h.bounded h.cap h.exact h0 (s+k+1) (s+k+1) (div_pos hδ hp)
  have he := h.copies hp' hd h0
  refine ⟨G,M,hm,he,hd,hg,h.edges hp',hf.trans_le (div_le_self hδ.le ht),fun B he' => ?_⟩
  rw [hm]
  exact (B.score_close h he hw hc (by rwa [he'])).trans_eq (div_mul_cancel₀ _ hp.ne')

theorem score_upper (hc : 0 < c) (h0 : Q.eval 0 = 0) (B : Plan) (hk : 0 < k) :
    B.score T c k ≤ T.bethe c := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨G,M,hm,he,_,hg,_,hf,hs⟩ := h.test hc h0 k B.r (half_pos hε)
  have h₁ := (abs_le.mp (hs B rfl)).1
  have h₂ := (abs_lt.mp hf).2
  linarith only [h₁,h₂,M.read_le B he hg hk]

theorem score_lower (hc : 0 < c) (h0 : Q.eval 0 = 0) (hε : 0 < ε) :
    ∃ (B : Plan) (k : ℕ), 0 < k ∧ T.bethe c ≤ B.score T c k + ε := by
  let δ := ε/6
  have hδ : 0 < δ := by unfold δ;positivity
  obtain ⟨k,s,hk,hk',hs⟩ := order_radius hc h.log_nn d hδ
  obtain ⟨G,M,hm,he,hd,hg,hw,hf,hh⟩ := h.test hc h0 k s hδ
  obtain ⟨U,hu,h₁⟩ := hs M hm he.exact (hg.mono (by omega)) hd
    (fun e => (hw e).1) (fun e => (hw e).2)
  obtain ⟨B,hb,h₂⟩ := M.plan_close U hu hδ
  obtain ⟨_,h₃⟩ := M.read_bounds B he (hg.mono (by omega)) hk
  rw [← hm] at hk'
  refine ⟨B,k,hk,?_⟩
  linarith only [show δ = ε/6 from rfl,hk',h₁,h₂,h₃,(abs_lt.mp hf).1,(abs_le.mp (hh B hb)).2]

end
end Bethe.Tree.Box
