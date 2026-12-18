module
public import Bethe.PaletteLimit

@[expose] public section
namespace Bethe.PaletteCount
noncomputable section
open Real Finset Filter Topology Graph
open scoped Classical
open Bethe.Tree MeasureTheory
variable {T : Bethe.Tree} {X : Type} [Fintype X] [DecidableEq X]
  {c W : ℝ} {x : T.V → ℝ}

def sendTable (c w x y : ℝ) : Option X × Option X → ℝ :=
  table c w (send c w x y) (send c w y x)
def joint (T : Bethe.Tree) (c : ℝ) (x : T.V → ℝ) (v : T.V) (i : ℕ) :
    Option X × Option X → ℝ := sendTable c (T.w v i) (x v) (x (T.move v i))

theorem split_decor (hc : 0 < c) (hX : (Fintype.card X:ℝ) = c) (hx : T.Trial c x) :
    Decor T (fun v => spread (X:=X) c (x v)) (joint T c x) := by
  have hf v i := send_fit hc (T.hw v i) (hx.unit hc v) (hx.unit hc (T.move v i))
  constructor
  · rintro (_|j)
    · exact hx.meas
    exact (measurable_const.sub hx.meas).div_const _
  · intro i z
    have hm := meas_send hc (T.mw i) hx.meas (hx.meas.comp (T.mm i)) (fun _ => T.hw _ _)
      (hx.unit hc) (fun _ => hx.unit hc _)
    have hn := meas_send hc (T.mw i) (hx.meas.comp (T.mm i)) hx.meas (fun _ => T.hw _ _)
      (fun _ => hx.unit hc _) (hx.unit hc)
    simp only [Function.comp_def] at hm hn
    have h (g : T.V → ℝ) (hg : Measurable g) (a : Option X) :
        Measurable fun v => spread c (g v) a := by
      cases a
      · exact hg
      exact (measurable_const.sub hg).div_const _
    have hw : Measurable (fun v => factor (T.w v i) z.1 z.2) := by
      unfold factor;split_ifs <;> fun_prop
    exact (((h _ hm _).mul (h _ hn _)).mul hw).div (by unfold Channel.M Channel.same;fun_prop)
  · exact fun v => ⟨spread_nn hc (hx.unit hc v),spread_sum hc hX _⟩
  · intro v i _
    refine ⟨table_nn hc (T.hw _ _) (hf v i).hu (hf v i).hv,?_⟩
    rw [Fintype.sum_prod_type]
    change ∑ a : Option X, rows (joint T c x v i) a = _
    unfold joint sendTable;rw [row_table hc hX _ (hf v i),spread_sum hc hX]
    exact T.hw _ _
  · exact fun v i _ => row_table hc hX (T.hw v i) (hf v i)
  · exact fun v i _ => col_table hc hX (T.hw v i) (hf v i)
  · intro v i hi a b
    unfold joint sendTable
    rw [T.same v i hi,T.reverse v i hi]; exact reverse _ _ _ _ _ _

theorem split_value (hc : 0 < c) (hX : (Fintype.card X:ℝ) = c) (hx : T.Trial c x) :
    payoffTree T (none : Option X) (fun v => spread c (x v)) (joint T c x) = T.extended c x := by
  have hi v : node T (none:Option X) (fun v => spread c (x v)) v = T.vertex c x v :=
    site_spread hc hX _ _
  have hj v i : bond T (joint (X:=X) T c x) v i = T.edge c x v i :=
    edge_table hc hX (T.hw _ _) (send_fit hc (T.hw v i) (hx.unit hc v) (hx.unit hc (T.move v i)))
  rw [payoffTree,funext hi,funext (fun v => funext (hj v))];rfl

def Propagates (T : Bethe.Tree) (c : ℝ) (p : T.V → Option X → ℝ)
    (r : T.V → ℕ → Option X × Option X → ℝ) (u : T.V → ℕ → ℝ) :=
  T.Solves c T.b u ∧ T.Nonneg u ∧
    (∀ᵐ v ∂T.μ, p v = spread c (spin c (T.total c T.b u v))) ∧
    (∀ᵐ v ∂T.μ, ∀ i ∈ T.ports v, r v i =
      table c (T.w v i) (spin c (u v i)) (spin c (T.flip u v i)))

theorem split_bp (X : Type) [DecidableEq X] (hc : 0 < c) (hx : T.Trial c x)
    (hb : T.BP c x (T.msg c x)) :
    Propagates T c (fun v => spread (X:=X) c (x v)) (joint T c x) (T.msg c x) := by
  refine ⟨hb.solved,hb.nonneg,hb.root.mono (fun v hv => congrArg (spread c) hv),?_⟩
  have hi : ∀ᵐ v ∂T.μ, 0 < x v ∧ x v < 1 := by
    filter_upwards [hb.root] with v hv
    rw [hv];exact ⟨spin_pos hc _,spin_lt hc _⟩
  filter_upwards [hi,T.ae_move hi] with v hv hy i he
  rw [Bethe.Tree.flip,hx.sent hc hv,hx.sent hc (hy i he),T.same v i he,T.reverse v i he]
  rfl
end
end Bethe.PaletteCount
