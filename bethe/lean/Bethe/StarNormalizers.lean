module
public import Bethe.StarAverages

@[expose] public section
namespace Bethe.Tree
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open GW Channel
variable {T : Tree} {c W : ℝ} {x : T.V → ℝ} {u : T.V → ℕ → ℝ}

def rootLog (T : Tree) (c : ℝ) (u : T.V → ℕ → ℝ) (v : T.V) :=
  log (exp (T.b v) * (∏ i ∈ T.ports v, plus (T.w v i) (spin c (T.flip u v i))) +
    c * ∏ i ∈ T.ports v, minus c (T.w v i) (spin c (T.flip u v i)))

theorem rootLog_split (T : Tree) (hc : 0 < c) (u : T.V → ℕ → ℝ) (v : T.V) :
    T.rootLog c u v =
      log (exp (T.total c T.b u v) + c) +
        ∑ i ∈ T.ports v, log (minus c (T.w v i) (spin c (T.flip u v i))) := by
  let m i := minus c (T.w v i) (spin c (T.flip u v i))
  have hm (i : ℕ) : 0 < m i := minus_pos hc (T.hw v i) (spin_unit hc _)
  have he (i : ℕ) : plus (T.w v i) (spin c (T.flip u v i)) = exp (T.receive c u v i) * m i := by
    rw [receive,g_shift hc (T.hw v i),mul_comm _ (m i)]
    exact (shift_mul hc (T.hw v i) (spin_unit hc _)).symm
  have hp := prod_pos (s:=T.ports v) (fun i _ => hm i)
  unfold rootLog total star
  simp_rw [he]
  change log (exp (T.b v) * (∏ i ∈ T.ports v, exp (T.receive c u v i) * m i) +
    c * ∏ i ∈ T.ports v, m i) = _
  rw [prod_mul_distrib,← Real.exp_sum,← mul_assoc,← Real.exp_add,← add_mul,
    log_mul (by positivity) hp.ne',log_prod (fun j _ => (hm j).ne')]

theorem BP.site (h : T.BP c x u) (hc : 0 < c) :
    T.rootLog c u =ᵐ[T.μ] fun v => T.vertex c x v + T.star (T.inputLog c x u) v := by
  filter_upwards [h.root] with v hv
  rw [T.rootLog_split hc,site_spin hc,← hv,vertex,Bethe.site,total,star,star]
  unfold inputLog contribution receive
  rw [sum_add_distrib,← Finset.mul_sum]
  ring

theorem BP.root_integrable (h : T.BP c x u) (hc : 0 < c) (hW : T.Bounded W)
    (hf : T.FiniteMean) (hx : T.Trial c x) : Integrable (T.rootLog c u) T.μ :=
  ((hx.vertex_int hc hW).add ((h.input_in hc hW hx).integrable hf)).congr (h.site hc).symm

theorem BP.bond (h : T.BP c x u) (hc : 0 < c) :
    T.star (T.edge c x) =ᵐ[T.μ] fun v =>
      T.star (T.inputLog c x u) v + T.star (T.flip (T.inputLog c x u)) v -
        T.star (T.pairTerm c u) v - T.star T.charge v := by
  have hh : ∀ᵐ v ∂T.μ, ∀ i ∈ T.ports v, x v =
      spin c (u v i + g c (T.w v i) (T.flip u v i)) := by
    filter_upwards [h.root,h.solved.balance] with v hv hs i hi
    exact hv.trans (congrArg (spin c) (hs i hi).symm)
  filter_upwards [hh,T.ae_move hh] with v hv hm
  unfold star
  rw [← sum_add_distrib,← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hy := hm i hi _ (T.incidence v i hi)
  have he : T.flip u (T.move v i) (T.back v i) = u v i := T.flip_flip u hi
  rw [T.same v i hi,he] at hy
  rw [flip,inputLog,inputLog,T.same v i hi,he]
  exact edge_identity hc (T.hw v i) (hv i hi) hy

theorem BP.evaluate (h : T.BP c x u) (hc : 0 < c) (hW : T.Bounded W)
    (hf : T.FiniteMean) (hx : T.Trial c x) :
    T.value c x + (∫ v, T.star T.charge v ∂T.μ)/2 =
      (∫ v, T.rootLog c u v ∂T.μ) - (∫ v, T.star (T.pairTerm c u) v ∂T.μ)/2 := by
  have h₁ := h.input_in hc hW hx
  have h₂ := (h.pair_in hc hW).integrable hf
  have h₃ := (charge_in hW).integrable hf
  have hi := h₁.integrable hf
  have hj := h₁.reverse.integrable hf
  unfold value utility
  rw [integral_add (hx.vertex_int hc hW) ((hx.edge_int hc hW hf).div_const 2),integral_div,
    integral_congr_ae (h.site hc),integral_add (hx.vertex_int hc hW) hi,
    integral_congr_ae (h.bond hc)]
  erw [integral_sub ((hi.add hj).sub h₂) h₃,integral_sub (hi.add hj) h₂,integral_add hi hj,
    ← h₁.transport]
  ring

end
end Bethe.Tree
