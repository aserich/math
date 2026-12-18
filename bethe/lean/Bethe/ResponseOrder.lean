module
public import Bethe.ResponseDiff

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {T : Tree} {c W L s t : ℝ} {d k r n : ℕ} {x y : T.V → ℝ}

variable {X : ℝ → T.V → ℝ} {u p : T.V → ℕ → ℝ}

variable {b : T.V → ℝ} {a : ℝ}

theorem combined (v : T.V) (j : ℕ) :
    T.receive c u v j +
      T.incrementAt c u v j (T.flip (T.raiseHalf c u a r) v j) =
    g c (T.w v j) (T.flip u v j + T.flip (T.raiseHalf c u a r) v j) := by
  rw [receive,incrementAt,add_sub_cancel]

theorem response_half_le (hc : 0 < c) (hu : T.Solves c b u)
    (hp : T.Solves c (fun v => b v+a) p) (h : T.Below u p) (r : ℕ) :
    ∀ᵐ v ∂T.μ, ∀ i ∈ T.ports v, u v i + T.raiseHalf c u a r v i ≤ p v i := by
  induction r with
  | zero => simpa [raiseHalf,Below] using h
  | succ r ih =>
    filter_upwards [hu.eqn,hp.eqn,T.ae_move ih] with v hv hq he i hi
    rw [hv i hi,hq i hi,raiseHalf,update,update,add_add_add_comm,← sum_add_distrib]
    refine add_le_add le_rfl (sum_le_sum fun j hj => ?_)
    have hm := (mem_erase.mp hj).2
    rw [combined]
    exact g_mono hc (T.hw _ _) (he j hm _ (T.incidence _ _ hm))

theorem response_compare (hc : 0 < c) (hu : T.Solves c b u)
    (hp : T.Solves c (fun v => b v+a) p) (h : T.Below u p) (r : ℕ) :
    ∀ᵐ v ∂T.μ, T.trialResponse c u b r v a ≤ spin c (T.total c (fun v => b v+a) p v) := by
  filter_upwards [T.ae_move (response_half_le hc hu hp h r)] with v he
  apply (spin_strict hc).monotone
  rw [raiseFull,total,total,star,star,add_add_add_comm,← sum_add_distrib]
  refine add_le_add le_rfl (sum_le_sum fun j hj => ?_)
  rw [combined]
  exact g_mono hc (T.hw _ _) (he j hj _ (T.incidence _ _ hj))

theorem On.solves (hx : T.On c t x) (hc : 0 < c)
    (hW : T.Bounded W) (hf : T.FiniteMean) (ht : 0 ≤ t) :
    T.Solves c (fun v => T.b v+t) (T.msg c x) ∧
    ∀ᵐ v ∂T.μ, x v = spin c (T.total c (fun w => T.b w+t) (T.msg c x) v) := by
  have ha := ((on_iff ht).mp hx).bp hc (T.field_bounded hW ht) hf
  exact ⟨⟨ha.solved.meas,ha.solved.eqn⟩,ha.root⟩

theorem On.increase (hx : T.On c t x) (hy : T.On c (t+a) y) (hc : 0 < c)
    (hW : T.Bounded W) (hf : T.FiniteMean) (ht : 0 ≤ t) (ha : 0 < a) (r : ℕ) :
    ∀ᵐ v ∂T.μ, T.trialResponse c (T.msg c x) (fun v => T.b v+t) r v a ≤ y v := by
  have hu := (hx.solves hc hW hf ht).1
  obtain ⟨hp,he⟩ := hy.solves hc hW hf (add_nonneg ht ha.le)
  have heq : (fun v => T.b v + (t+a)) = (fun v => T.b v + t+a) :=
    funext fun _ => (add_assoc ..).symm
  rw [heq] at hp he
  have hh := hx.messages hy hc hW hf ht (lt_add_of_pos_right _ ha)
  filter_upwards [he,response_compare hc hu hp hh r] with v hv hy
  exact hy.trans_eq hv.symm

end
end Bethe.Tree
