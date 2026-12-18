module
public import Bethe.Actions

@[expose] public section
namespace Bethe.Actions
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {T S : Tree} {c W ε : ℝ} {d k r n : ℕ} {Q : Palette} (A : Actions c)
  {v : T.V} {u : S.V}


instance measurable : MeasurableSpace A.X := ⊤
instance discrete : DiscreteMeasurableSpace A.X := ⟨fun _ => trivial⟩
instance measurableSingleton : MeasurableSingletonClass A.X := ⟨fun _ => trivial⟩

theorem label_trial {x : T.V → A.X} (hx : Measurable x) : T.Trial c (A.label ∘ x) :=
  ⟨meas_discrete A.label hx,fun v => A.ok (x v)⟩

theorem transfer_m (he : T.Exact Q) {p : T.V → Dist A.X} (hp : T.Known Q.toPaint r p)
    {x : T.V → A.X} (hx : Measurable x) (i : ℕ) :
    Measurable (fun v => A.transfer T p x v i) := by
  obtain ⟨g,hg⟩ := hp.factor
  have hm := (Q.meas.comp (T.mw i)).prodMk ((T.mcode Q.toPaint r).prodMk
    (((T.mcode Q.toPaint r).comp (T.mm i)).prodMk hx))
  have ht := meas_discrete (fun z : ℕ × ℕ × ℕ × A.X => A.split (Q.read z.1)
    (g z.2.1) (g z.2.2.1) z.2.2.2) hm
  simpa only [Function.comp_apply,he.2,← hg,transfer] using ht

theorem payoff_m (he : T.Exact Q) {p : T.V → Dist A.X} (hp : T.Known Q.toPaint r p)
    {x : T.V → A.X} (hx : Measurable x) : Measurable (fun v => A.payoff T p v (x v)) := by
  exact (A.label_trial hx).vertex_m.add (T.mstar (A.transfer_m he hp hx))

theorem payoff_int (hc : 0 < c) (hW : T.Bounded W) (hd : T.Cap d)
    (he : T.Exact Q) {p : T.V → Dist A.X} (hp : T.Known Q.toPaint r p)
    {x : T.V → A.X} (hx : Measurable x) : Integrable (fun v => A.payoff T p v (x v)) T.μ :=
  int_bound (A.payoff_m he hp hx) (fun v => A.payoff_abs hc hW hd p v _)

theorem payoff_match (he : T.Exact Q) (he' : S.Exact Q) {p : T.V → Dist A.X} {q : S.V → Dist A.X}
    (hp : ∀ v u, T.code Q.toPaint r v = S.code Q.toPaint r u → p v = q u)
    (h : T.code Q.toPaint (r+1) v = S.code Q.toPaint (r+1) u) :
    A.payoff T p v = A.payoff S q u := by
  funext a
  rw [payoff,payoff,he.field_eq he' h]
  refine congrArg _ (Tree.star_match h ?_)
  intro i _ j _ hw hh
  rw [transfer,transfer,he.weight_eq he' hw,hp _ _ (Tree.code_step.mp h).1,hp _ _ hh]

def symPay (T : Tree) (p : T.V → Dist A.X) (x : T.V → A.X) (v : T.V) :=
  T.vertex c (A.label ∘ x) v +
    (T.star (A.transfer T p x) v + T.star (T.flip (A.transfer T p x)) v)/2

theorem symPay_integral (hc : 0 < c) (hW : T.Bounded W) (hd : T.Cap d)
    (he : T.Exact Q) {p : T.V → Dist A.X} (hp : T.Known Q.toPaint r p)
    {x : T.V → A.X} (hx : Measurable x) :
    Integrable (A.symPay T p x) T.μ ∧
    (∫ v, A.symPay T p x v ∂T.μ) = ∫ v, A.payoff T p v (x v) ∂T.μ := by
  have hf := hd.finite
  have h1 := (A.label_trial hx).vertex_int hc hW
  have hm := A.transfer_m he hp hx
  have hb (v : T.V) (i : ℕ) (_ : i ∈ T.ports v) := A.transfer_abs hc hW p x v i
  have h2 := T.star_int hf hm hb
  have h3 := T.star_int hf (T.mflip hm) (fun v i hi => hb _ _ (T.incidence v i hi))
  have h4 : Integrable (fun v => (T.star (A.transfer T p x) v + T.star (T.flip (A.transfer T p x)) v)/2) T.μ :=
    (h2.add h3).div_const (2:ℝ)
  refine ⟨h1.add h4,?_⟩
  have hh : (fun v => A.payoff T p v (x v)) =
      fun v => T.vertex c (A.label ∘ x) v + T.star (A.transfer T p x) v := rfl
  rw [hh,integral_add h1 h2]
  unfold symPay
  rw [integral_add h1 h4,integral_div,integral_add h2 h3,← T.transport hf _ hm hb]
  ring

theorem payoff_bound (hc : 0 < c) (hW : T.Bounded W) (hd : T.Cap d)
    (he : T.Exact Q) {p : T.V → Dist A.X} (hp : T.Known Q.toPaint r p)
    {x : T.V → A.X} (hx : Measurable x) :
    T.value c (A.label ∘ x) ≤ ∫ v, A.payoff T p v (x v) ∂T.μ := by
  obtain ⟨hs,hr⟩ := A.symPay_integral hc hW hd he hp hx
  rw [← hr]
  refine integral_mono ((A.label_trial hx).utility_int hc hW hd.finite) hs fun v => ?_
  apply add_le_add le_rfl
  apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℝ) ≤ 2)
  unfold Tree.star;rw [← sum_add_distrib]
  exact sum_le_sum fun _ hi => A.transfer_le hc p x hi

theorem draw_m {p : T.V → Dist A.X} (hp : T.Known Q.toPaint r p) (z : ℝ) :
    Measurable (A.draw T p z) :=
  Tree.Known.m (T:=T) (P:=Q.toPaint) (r:=r) (fun v u h => by rw [draw,draw,hp v u h])

theorem payoff_sharp (hc : 0 < c) (hW : T.Bounded W) (hd : T.Cap d)
    (he : T.Exact Q) {p : T.V → Dist A.X} (hp : T.Known Q.toPaint r p) {z : ℝ} (hz : z ≤ 1) :
    T.value c (A.label ∘ A.draw T p z) = ∫ v, A.payoff T p v (A.draw T p z v) ∂T.μ := by
  rw [← (A.symPay_integral hc hW hd he hp (A.draw_m (Q:=Q) hp z)).2]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  rw [Tree.utility,symPay]
  congr 2
  unfold Tree.star;rw [← sum_add_distrib]
  exact sum_congr rfl fun _ hi => A.transfer_eq hc p hz hi

end
end Bethe.Actions
