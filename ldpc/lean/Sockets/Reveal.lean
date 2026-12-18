module
public import Sockets.Wiring

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S : Type} [Fintype S] {n k m j l : ℕ} {a b d t c C : ℝ} {p : Dist S}
  {L K M : Rate (Config S n)} {R : Rate S}
variable [Nonempty S] {T : Type} [Fintype T] {U : Rate T} {q : Dist T}
  {α : T → S} {c₀ : S} {f : T → ℝ} {Λ : Dist T → ℝ}

theorem inhabited_of_prior (q : Dist T) : Nonempty T := by
  by_contra! h
  have he := q.one
  simp at he

def expose (S : Type) [Fintype S] [Nonempty S] : Rate S :=
  draw (Dist.uniform S) fun x => (Fintype.card S:ℝ) • ⇑(atom x)

def revealAt (α : T → S) : Rate T := pull (expose S) α

theorem expose_block (S : Type) [Fintype S] [Nonempty S] :
    Block (expose S) (Fintype.card S) := by
  classical
  have hn : (0:ℝ) < Fintype.card S := by positivity
  apply Block.drawn _ (by exact_mod_cast Fintype.card_pos (α := S))
  · intro x i
    change (Fintype.card S:ℝ) * atom x i ∈ _
    exact ⟨mul_nonneg hn.le ((atom x).nn i),mul_le_of_le_one_right hn.le ((atom x).le i)⟩
  intro i
  rw [Dist.uniform_E]
  simp [atom_apply,mul_ite]

omit [Fintype T] in
theorem reveal_block (α : T → S) : Block (revealAt α) (Fintype.card S) :=
  (expose_block S).map α

def eventAt (α : T → S) (c : S) (x : T) := atom c (α x)

omit [Fintype T] [Nonempty S] in
theorem eventAt_nn (α : T → S) (c : S) : 0 ≤ eventAt α c := fun x => (atom c).nn (α x)

omit [Fintype T] in
theorem reveal_formula (α : T → S) (g : (T → ℝ) → ℝ) :
    revealAt α g = (Dist.uniform S).E (fun c => g ((Fintype.card S:ℝ) • eventAt α c)) := rfl

theorem reveal_test (q : Dist T) (α : T → S) (hf : Continuous Λ) :
    av (out q (revealAt α)) Λ =
      ∑ c, weighted q Λ ((q : T → ℝ) * eventAt α c) := by
  have hn : (0:ℝ) < Fintype.card S := by positivity
  rw [(reveal_block α).out_test q hf,reveal_formula,Dist.uniform_E,div_eq_iff hn.ne',
    mul_comm,Finset.mul_sum]
  exact sum_congr rfl fun c _ => by
    rw [mul_smul_comm,weighted_scale q Λ (mul_nonneg q.nn (eventAt_nn α c)) hn.le]

omit [Fintype T] [Nonempty S] in
theorem eventAt_eval (α : T → S) (c : S) (v : S → ℝ) :
    eventAt α c * (v ∘ α) = v c • eventAt α c := by
  classical
  funext i
  by_cases h : c = α i
  · simp [eventAt,atom_apply,h]
  simp [eventAt,atom_apply,h]

theorem reveal_all (h : Block R b) (α : T → S) (q : Dist T) :
    out q (revealAt α ⋆ₛ pull R α) = out q (revealAt α) := by
  refine av_ext fun Λ hΛ => ?_
  rw [((reveal_block α).times (h.map α)).out_test q hΛ,(reveal_block α).out_test q hΛ,
    together,reveal_formula,reveal_formula]
  refine (Dist.uniform S).eq fun c => ?_
  rw [pull_apply]
  let w := (Fintype.card S:ℝ) • eventAt α c
  have hn : 0 ≤ (q : T → ℝ) * w := mul_nonneg q.nn (smul_nonneg (by positivity)
    (eventAt_nn _ _))
  have he := h.atom.right (fun v => v c) (weighted q Λ ((q : T → ℝ)*w))
  rw [h.coord,one_mul] at he
  refine Eq.trans ?_ he
  apply h.eq
  intro v hv
  dsimp only [w]
  rw [smul_mul_assoc,eventAt_eval,smul_comm (Fintype.card S:ℝ),mul_smul_comm,
    weighted_scale q Λ hn (hv c).1]

theorem reveal_order (h : Block R b) (α : T → S) (q : Dist T) :
    Below (out q (pull R α)) (out q (revealAt α)) := by
  have hq := (h.map α).learn (reveal_block α).toChan q
  rw [(h.map α).exchange (reveal_block α),reveal_all h] at hq
  exact hq

omit [Nonempty S] in
theorem eventAt_cov (q : Dist T) (α : T → S) (f : T → ℝ) (c : S) :
    (covariance q f (eventAt α c))^2 ≤
      weighted q (surprise q f) ((q : T → ℝ) * eventAt α c) := by
  have hv := eventAt_nn α c
  have hq : q.E (eventAt α c) ≤ 1 :=
    (q.bounds fun i => show eventAt α c i ∈ Set.Icc (0:ℝ) 1 from
      ⟨hv i,(atom c).le _⟩).2
  rcases (q.nonneg hv).eq_or_lt with he|hp
  · have hh := post_E_mul q hv f
    rw [← he,zero_mul] at hh
    have hc : covariance q f (eventAt α c) = 0 := by
      simp only [covariance,← he,mul_zero,sub_zero]
      exact (congrArg q.E (funext fun _ => mul_comm _ _)).trans hh.symm
    rw [hc,zero_pow (by decide : 2 ≠ 0)]
    exact weighted_nonneg _ (fun _ => sq_nonneg _) _
  rw [weighted_surprise q f hv hp]
  exact le_div_self (sq_nonneg _) hp hq

theorem reveal_pay (q : Dist T) (α : T → S) (f : T → ℝ) (c : S) :
    (covariance q f (eventAt α c))^2 ≤
      av (out q (revealAt α)) (moment f) - moment f q := by
  rw [moment_decomp ((reveal_block α).bary q),reveal_test q α (surprise_ct q f)]
  exact (eventAt_cov q α f c).trans (single_le_sum (f := fun y => weighted q (surprise q f)
    ((q : T → ℝ) * eventAt α y)) (fun _ _ => weighted_nonneg q
      (fun _ => sq_nonneg _) _) (mem_univ c))
end
end Sockets

