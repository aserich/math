module
public import Bethe.Bipartite

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal


namespace Graph
variable {G H : Graph} {x : G.V} {y : H.V} {v u : G.V} {F : Finset G.E} {d r : ℕ}

def toNumber (x : G.V) : ↥(G.ports x) ≃ ↥(G.portSet x) := Equiv.ofBijective
  (fun i => (⟨number i.val,mem_image.mpr ⟨_,i.property,rfl⟩⟩ : ↥(G.portSet x)))
  ⟨fun _ _ h => Subtype.ext (number_inj (congrArg Subtype.val h)),by
    rintro ⟨z,hz⟩;obtain ⟨a,ha,rfl⟩ := mem_image.mp hz;exact ⟨⟨a,ha⟩,rfl⟩⟩

@[simp] theorem toNumber_val (z : ↥(G.ports x)) : (toNumber x z).val = number z.val := rfl

theorem subtype_sum {A : Type*} [AddCommMonoid A] (x : G.V) (f : ℕ → A) :
    (∑ i ∈ G.portSet x, f i) = ∑ z ∈ G.ports x, f (number z) :=
  sum_image number_inj.injOn

theorem degree_map (e : ↥(G.ports x) ≃ ↥(H.ports y)) : G.degree x = H.degree y := by
  simpa only [Fintype.card_coe,port_card] using Fintype.card_congr e

variable {m : ℕ} [NeZero m] (σ : G.Sheets m)

def projectDart (z : (G.lift σ).Dart) : G.Dart := (z.1.1,z.2)

@[simp] theorem src_project (z : (G.lift σ).Dart) :
    G.src (projectDart σ z) = ((G.lift σ).src z).1 := by cases z with | mk e b => cases b <;> rfl
@[simp] theorem dst_project (z : (G.lift σ).Dart) :
    G.dst (projectDart σ z) = ((G.lift σ).dst z).1 := by cases z with | mk e b => cases b <;> rfl

def liftPort (x : (G.lift σ).V) : ↥((G.lift σ).ports x) ≃ ↥(G.ports x.1) :=
  Equiv.ofBijective (fun z => (⟨projectDart σ z.val,
    mem_ports.mpr (by rw [src_project,mem_ports.mp z.property])⟩ : ↥(G.ports x.1))) (by
    constructor
    · rintro ⟨⟨⟨e,i⟩,b⟩,he⟩ ⟨⟨⟨f,j⟩,a⟩,hf⟩ h
      have hh : (e,b) = (f,a) := congrArg Subtype.val h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hh
      have ht := congrArg Prod.snd ((mem_ports.mp he).trans (mem_ports.mp hf).symm)
      cases b
      · obtain rfl : i = j := (σ e).injective ht; rfl
      obtain rfl : i = j := ht; rfl
    rintro ⟨⟨e,b⟩,he⟩
    rw [mem_ports] at he
    cases b
    · refine ⟨⟨((e,(σ e).symm x.2),false),mem_ports.mpr ?_⟩,rfl⟩
      exact Prod.ext he ((σ e).apply_symm_apply x.2)
    exact ⟨⟨((e,x.2),true),mem_ports.mpr (Prod.ext he rfl)⟩,rfl⟩)

def includeDart (F : Finset G.E) (z : (G.keepEdges F).Dart) : G.Dart := (z.1.val,z.2)

def keepPort (h : ∀ e, G.touch e x → e ∈ F) :
    ↥((G.keepEdges F).ports x) ≃ ↥(G.ports x) := Equiv.ofBijective
  (fun z => (⟨includeDart F z.val,mem_ports.mpr ((mem_ports (G:=G.keepEdges F) (z:=z.val)).mp z.property)⟩ : ↥(G.ports x))) (by
    constructor
    · intro a b he
      have ht : includeDart F a.val = includeDart F b.val := congrArg Subtype.val he
      exact Subtype.ext (Prod.ext (Subtype.ext (Prod.mk.inj ht).1) (Prod.mk.inj ht).2)
    rintro ⟨⟨e,b⟩,he⟩
    have hh := mem_ports.mp he
    have hh' : G.touch e x := by cases b; exact .inr hh; exact .inl hh
    exact ⟨⟨(⟨e,h _ hh'⟩,b),mem_ports.mpr hh⟩,rfl⟩)

end Graph

namespace Model
open Graph
variable {G H : Graph} {x : G.V} {y : H.V} {P : Paint} {M : Model G} {N : Model H} {r : ℕ}

theorem code_ports (he : M.unroll.code P r x = N.unroll.code P r y)
    (e : ↥(G.ports x) ≃ ↥(H.ports y))
    (hw : ∀ i, P.mark (M.w i.val.1) = P.mark (N.w (e i).val.1))
    (hn : ∀ i, M.unroll.code P r (G.dst i.val) = N.unroll.code P r (H.dst (e i).val)) :
    M.unroll.code P (r+1) x = N.unroll.code P (r+1) y := by
  refine Tree.code_intro he ((toNumber x).symm.trans (e.trans (toNumber y))) ?_ ?_
  · intro j
    obtain ⟨i,rfl⟩ := (toNumber x).surjective j
    change P.mark (M.portWeight _) = P.mark (N.portWeight (toNumber y (e ((toNumber x).symm _))).val)
    simp only [Equiv.symm_apply_apply,toNumber_val,portWeight_num];exact hw i
  intro j
  obtain ⟨i,rfl⟩ := (toNumber x).surjective j
  change M.unroll.code P r (G.stepTo x _) =
    N.unroll.code P r (H.stepTo y (toNumber y (e ((toNumber x).symm _))).val)
  simp only [Equiv.symm_apply_apply,toNumber_val,stepTo_num];exact hn i

variable (M) {m : ℕ} [NeZero m] (σ : G.Sheets m)

theorem lift_code (P : Paint) (r : ℕ) (x : (G.lift σ).V) :
    (M.lifted σ).unroll.code P r x = M.unroll.code P r x.1 := by
  induction r generalizing x with
  | zero =>
    have hd := ((M.lifted σ).unroll_degree x).trans ((lift_degree σ x.1 x.2).trans
      (M.unroll_degree x.1).symm)
    exact congrArg number (Prod.ext rfl hd)
  | succ r ih =>
    refine code_ports (ih x) (liftPort σ x) (fun _ => rfl) fun i => ?_
    change _ = M.unroll.code P r (G.dst (projectDart σ i.val))
    rw [dst_project];exact ih _

theorem lift_same : (M.lifted σ).unroll.Same M.unroll := by
  intro P r f _
  unfold Tree.test
  erw [unroll_integral,unroll_integral]
  change (∑ x : G.V × Fin m, f ((M.lifted σ).unroll.code P r x)) / (G.lift σ).n = _
  simp only [M.lift_code σ,lift_n,Fintype.sum_prod_type,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,← Finset.mul_sum]
  rw [mul_comm G.n,mul_div_mul_left _ _ (by exact_mod_cast NeZero.ne m)]

end Model
end
end Bethe
