module
public import Bethe.PaletteWire

@[expose] public section
namespace Bethe.PaletteCount
noncomputable section
open Real Finset Filter Topology Graph
open scoped Classical
open Bethe.Tree MeasureTheory
variable {T : Bethe.Tree} {X : Type} [Fintype X] [DecidableEq X]
  {p : T.V → X → ℝ} {r : T.V → ℕ → X × X → ℝ} {c W : ℝ} {d : ℕ}

theorem bounded_limit (a : X) (hc : 0 < c) (hX : (Fintype.card X:ℝ)-1 = c)
    (hd : T.Cap d) (hW : T.Bounded W) (h : Decor T p r) :
    (∫ x, totalPay T a p r x ∂T.μ) ≤ T.best c := by
  have : Nonempty X := ⟨a⟩
  apply le_of_forall_pos_le_add
  intro ε he
  let t := ε/((d:ℝ)+3)
  have ht : 0 < t := by unfold t;positivity
  obtain ⟨P,n,δ,hδ,hh⟩ := stable hd hW hc ht
  obtain ⟨_,u,_,hu,hs⟩ := control (f:=site a) (cont_site a) W ht
  obtain ⟨_,w,_,hw,hb⟩ := control (f:=edge (X:=X)) cont_edge W ht
  let η := min u w / (Fintype.card X+2:ℝ)
  have hη : 0 < η := by unfold η;positivity
  have heq : (Fintype.card X+2:ℝ)*η = min u w := mul_div_cancel₀ _ (by positivity)
  obtain ⟨A,B,hA,hB,ha,hf⟩ := h.bounded a hd hW
  have h1 : Measurable (totalPay T a p r) := (h.meas_node a).add (h.meas_bond.div_const 2)
  have h2 (v : T.V) : |totalPay T a p r v| ≤ A+B := by
    apply (abs_add_le _ _).trans
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact add_le_add (ha v) ((div_le_self (abs_nonneg _) (by norm_num)).trans (hf v))
  obtain ⟨J,fj,nj,v,e,hm,hp,hr,hl⟩ := rich hd P n hδ ht hη h.mp h.law h1 (add_nonneg hA hB) h2
  have hv := sample_le e a hc hd hW hX h hη ht
    (fun b h' x hx y hy hz => (hs b h' x hx).2 y hy (fun i =>
      (hz i).trans (heq.trans_le (min_le_left _ _))))
    (fun b h' x hx y hy hz => (hb b h' x hx).2 y hy (fun i =>
      (hz i).trans (heq.trans_le (min_le_right _ _)))) hr
  let L := Bipartite.system e hc
  have h3 : L.unroll.Cap d := L.unroll_cap (fun x =>
    (Bipartite.degree_eq e x).symm.trans_le (hd _))
  have h4 : L.unroll.Bounded W := L.unroll_bounded
    ⟨hW.1,fun x => hW.2.1 _,fun z => hW.2.2 _ _⟩
  have h5 : L.bethe ≤ T.best c + t :=
    L.unroll_best.symm.trans_le (hh _ h3 h4 (Bipartite.approximate hp hc hm))
  have h6 : t*((d:ℝ)+3) = ε := div_mul_cancel₀ _ (by positivity)
  change _ ≤ L.bethe + _ at hv
  linarith only [hl,hv,h5,h6]

theorem tree_upper (a : X) (hc : 0 < c) (hX : (Fintype.card X:ℝ)-1 = c)
    (hW : T.Bounded W) (h : Decor T p r) :
    payoffTree T a p r ≤ (T.bethe c : EReal) := by
  rw [bethe_eq hc hW]
  apply ge_of_tendsto (show Tendsto (fun d => (((T.cut d).best c):EReal)) atTop (𝓝 (T.optimum c:EReal))
    from (continuous_coe_real_ereal.tendsto _).comp (optimum_limit hc hW))
  apply Eventually.of_forall
  intro d
  have hg := h.cut d
  have hd := T.cut_cap d
  have hb := T.cut_bounded hW d
  have hl : payoffTree T a p r ≤ payoffTree (T.cut d) a p r := by
    have ht : edgeLoss (T.cut d).μ ((T.cut d).star (bond (T.cut d) r)) ≤
        edgeLoss T.μ (T.star (bond T r)) := by
      apply lintegral_mono (μ:=T.μ)
      intro v
      have h1 : T.star (bond T r) v ≤ (T.cut d).star (bond (T.cut d) r) v :=
        sum_le_sum_of_subset_of_nonpos (f:=bond T r v) (T.cut_sub d v)
          fun i hi _ => edge_nonpos (h.joint v i hi) (T.hw v i)
      exact ENNReal.ofReal_le_ofReal (neg_le_neg (div_le_div_of_nonneg_right h1 (by norm_num : (0:ℝ) ≤ 2)))
    exact EReal.sub_le_sub le_rfl (EReal.coe_ennreal_le_coe_ennreal_iff.mpr ht)
  obtain ⟨_,_,_,_,ha,hb'⟩ := hg.bounded a hd hb
  have hi := int_bound (hg.meas_node a) ha (μ:=(T.cut d).μ)
  have hj := int_bound hg.meas_bond hb' (μ:=(T.cut d).μ)
  unfold payoffTree at hl
  refine hl.trans ?_
  erw [extendedPair_real _ hj hg.nonpos,EReal.coe_le_coe_iff]
  have hu := bounded_limit a hc hX hd hb hg
  unfold totalPay at hu
  erw [integral_add hi (hj.div_const _),integral_div] at hu
  exact hu
end
end Bethe.PaletteCount
