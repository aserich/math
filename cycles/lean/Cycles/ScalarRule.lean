module
public import Cycles.IndexedLimit
public import Mathlib.Topology.Order.ProjIcc

@[expose] public section
namespace Cycles
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical


abbrev Token := ↥(Set.Icc (0:ℝ) 1)
abbrev Uniforms (E : Type) := (E → Token) × (E → Token)

/-- A measurable scalar probability on the labelled edge ball of a finite
simple graph. The labels and the output are in the closed unit interval.
The condition uses all priorities and only strictly earlier uniforms. -/
structure OrderRule (s : ℕ) where
  read : ∀ G : Graph, Uniforms G.E → G.E → Token
  meas : ∀ G e, Measurable (fun z => read G z e)
  same : ∀ {G H : Graph} {i j R},
    G.net.Iso H.net (2*s+1) (G.edge i) (H.edge j) R →
    ∀ w : Uniforms G.E, ∀ z : Uniforms H.E,
    (∀ ⦃a b⦄, R (G.edge a) (H.edge b) → z.1 b = w.1 a) →
    (∀ ⦃a b⦄, R (G.edge a) (H.edge b) → w.1 a < w.1 i → z.2 b = w.2 a) →
    read G w i = read H z j

namespace OrderRule
variable {E : Type} {s : ℕ}

def clip : ℝ → Token := Set.projIcc _ _ zero_le_one
def clamp (z : Sample E) : Uniforms E := (clip ∘ z.1,clip ∘ z.2)
def val (z : Uniforms E) : Sample E := (Subtype.val ∘ z.1,Subtype.val ∘ z.2)

theorem clip_meas : Measurable clip := continuous_projIcc.measurable

theorem clamp_meas : Measurable (clamp (E:=E)) :=
  (Measurable.of_eval (fun i => clip_meas.comp ((measurable_pi_apply i).comp measurable_fst))).prodMk
    (Measurable.of_eval (fun i => clip_meas.comp ((measurable_pi_apply i).comp measurable_snd)))

theorem val_meas : Measurable (val (E:=E)) :=
  (Measurable.of_eval (fun i =>
    measurable_subtype_coe.comp ((measurable_pi_apply i).comp measurable_fst))).prodMk
    (Measurable.of_eval (fun i =>
      measurable_subtype_coe.comp ((measurable_pi_apply i).comp measurable_snd)))

@[simp] theorem clamp_val (z : Uniforms E) : clamp (val z) = z := by
  ext i <;> simp [clamp,val,clip]

theorem val_clamp [Fintype E] : ∀ᵐ z ∂labels E, val (clamp z) = z := by
  have ha : ∀ᵐ z ∂labels E, ∀ i, z.1 i ∈ Set.Icc (0:ℝ) 1 :=
    measurePreserving_fst.quasiMeasurePreserving.ae Labels.all_in
  have hb : ∀ᵐ z ∂labels E, ∀ i, z.2 i ∈ Set.Icc (0:ℝ) 1 :=
    measurePreserving_snd.quasiMeasurePreserving.ae Labels.all_in
  filter_upwards [ha,hb] with z h k
  ext i <;> simp only [val,clamp,clip,Function.comp_apply,
    Set.projIcc_of_mem zero_le_one (h i),Set.projIcc_of_mem zero_le_one (k i)]

def coin (x : Token) : Dist Bool :=
  ⟨fun i => if i then x.val else 1 - x.val,
    fun i => by cases i; exact sub_nonneg.mpr x.property.2; exact x.property.1,
    by simp⟩

theorem coin_prob (x : Token) : coin x true = x.val := rfl

def policy (p : OrderRule s) (G : Graph) : Policy G.E Bool where
  p z i := coin (p.read G (clamp z) i)
  meas i x := by
    have hm := measurable_subtype_coe.comp ((p.meas G i).comp clamp_meas)
    cases x
    · exact measurable_const.sub hm
    · exact hm
  earlier i t u v h := by
    apply congrArg coin
    refine p.same (G:=G) (H:=G) (Network.Iso.refl ..) _ _ ?_ ?_
    · intro a b he
      obtain rfl := Sum.inl.inj he.2
      rfl
    · intro a b he hl
      obtain rfl := Sum.inl.inj he.2
      exact congrArg clip (h a ((Set.monotone_projIcc zero_le_one).reflect_lt hl)).symm

theorem policy_same (p : OrderRule s) {G H : Graph} {i j R}
    (h : G.net.Iso H.net (2*s+1) (G.edge i) (H.edge j) R)
    (w : Sample G.E) (z : Sample H.E)
    (ht : ∀ ⦃a b⦄, R (G.edge a) (H.edge b) → z.1 b = w.1 a)
    (hu : ∀ ⦃a b⦄, R (G.edge a) (H.edge b) → w.1 a < w.1 i → z.2 b = w.2 a) :
    (p.policy G).p w i = (p.policy H).p z j :=
  congrArg coin (p.same h _ _ (fun _ _ h' => congrArg clip (ht h'))
    (fun _ _ h' hl => congrArg clip (hu h' ((Set.monotone_projIcc zero_le_one).reflect_lt hl))))

def restrict (p : EdgeRule s) : OrderRule s where
  read G z i := ⟨(p.use G.net).prob (val z) i, ((p.use G.net).p _ _).nn _,
    ((p.use G.net).p _ _).le _⟩
  meas G i := (((p.use G.net).meas_prob i).comp val_meas).subtype_mk
  same := by
    intro G H i j R h w z ht hu
    apply Subtype.ext
    have ha := p.same h (val w) (val z) (fun _ _ a => congrArg Subtype.val (ht a))
      (fun _ _ a hl => congrArg Subtype.val (hu a hl))
    exact congrArg (fun q : Dist Bool => q true) ha

instance : Nonempty (OrderRule s) := ⟨restrict (Classical.arbitrary (EdgeRule s))⟩

end OrderRule
end
end Cycles
