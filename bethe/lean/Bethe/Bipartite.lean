module
public import Bethe.Wiring

@[expose] public section
namespace Bethe.Tree.Bipartite
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {T : Tree} {d r s : ℕ} {P : Paint} {Q : Palette} {δ c W : ℝ}
    {I : Type} [Fintype I] [Nonempty I] {v : I → T.V} (e : Equiv.Perm (T.Stub v))

abbrev network : Graph where
  V := I × Bool
  E := T.Stub v
  left z := (z.1,true)
  right z := ((e z).1,false)

def system (hc : 0 < c) : Model (network e) where
  c := c
  hc := hc
  b x := T.b (v x.1)
  w z := T.w (v z.1) z.2.val
  hb _ := T.hb _
  hw _ := T.hw _ _

def dart (x : I × Bool) (i : ↥(T.ports (v x.1))) : (network e).Dart :=
  (if x.2 then ⟨x.1,i⟩ else e.symm ⟨x.1,i⟩,x.2)

theorem at_vertex (x : I × Bool) (i : ↥(T.ports (v x.1))) : (network e).src (dart e x i) = x := by
  obtain ⟨a,_|_⟩ := x <;> simp [dart,Graph.src,network]

def label (x : I × Bool) (i : ↥(T.ports (v x.1))) : ↥((network e).portSet x) :=
  ⟨number (dart e x i),((network e).num_port x _).mpr (at_vertex e x i)⟩

theorem label_bij (x : I × Bool) : Function.Bijective (label e x) := by
  constructor
  · intro j k he
    have hh := number_inj (congrArg Subtype.val he : number (dart e x j) = number (dart e x k))
    obtain ⟨a,_|_⟩ := x
    · simpa [dart] using hh
    simpa [dart] using hh
  rintro ⟨y,hy⟩
  obtain ⟨⟨z,b⟩,hz,rfl⟩ := mem_image.mp hy
  obtain rfl := Graph.mem_ports.mp hz
  cases b
  · refine ⟨(e z).2,Subtype.ext (congrArg number ?_)⟩
    change (e.symm ⟨(e z).1,(e z).2⟩,false) = (z,false)
    simp
  exact ⟨z.2,rfl⟩

def bij (x : I × Bool) := Equiv.ofBijective _ (label_bij e x)

theorem degree_eq (x : I × Bool) :
    T.degree (v x.1) = (network e).degree x := by
  have he := Fintype.card_congr (bij e x)
  rw [Fintype.card_coe,Fintype.card_coe,Graph.portSet,card_image_of_injective _ number_inj,
    Graph.port_card] at he
  exact he

variable {e}

theorem matched (he : Paired P r v e) (hc : 0 < c) (x : I × Bool) (i : ↥(T.ports (v x.1))) :
    P.mark (T.w (v x.1) i.val) = P.mark ((system e hc).w (dart e x i).1) ∧
    T.code P r (T.move (v x.1) i.val) = T.code P r (v ((network e).dst (dart e x i)).1) := by
  obtain ⟨a,_|_⟩ := x
  · have hh := he (e.symm ⟨a,i⟩)
    rw [Equiv.apply_symm_apply] at hh
    exact ⟨(Prod.mk.inj (Prod.mk.inj hh).2).1,(Prod.mk.inj (Prod.mk.inj hh).2).2⟩
  exact ⟨rfl,(Prod.mk.inj (he ⟨a,i⟩)).1.symm⟩

theorem code (he : Paired P r v e) (hc : 0 < c) (hr : s ≤ r+1) (x : I × Bool) :
    T.code P s (v x.1) = (system e hc).unroll.code P s x := by
  induction s generalizing x with
  | zero =>
    have hh : T.degree (v x.1) = (system e hc).unroll.degree x :=
      (degree_eq e x).trans ((system e hc).unroll_degree x).symm
    exact congrArg number (Prod.ext rfl hh)
  | succ s ih =>
    refine code_intro (ih (Nat.le_of_succ_le hr) x) (bij e x) ?_ ?_
    · intro i
      change _ = P.mark ((system e hc).portWeight (number (dart e x i)))
      rw [Model.portWeight_num]
      exact (matched he hc x i).1
    intro i
    change _ = (system e hc).unroll.code P s ((network e).stepTo x (number (dart e x i)))
    rw [Graph.stepTo_num]
    exact (code_mono (matched he hc x i).2 (Nat.le_of_succ_le_succ hr)).trans
      (ih (Nat.le_of_succ_le hr) _)

theorem approximate (he : Paired P r v e) (hc : 0 < c) (hs : T.Models P (r+1) δ v)
    (f : ℕ → ℝ) (hf : ∀ i, |f i| ≤ 1) :
    |(system e hc).unroll.test P (r+1) f - T.test P (r+1) f| < δ := by
  have ha := hs.2 (fun u => f (T.code P (r+1) u))
    (fun _ _ h => congrArg f h) (fun _ => hf _)
  have heq : (system e hc).unroll.test P (r+1) f =
      (∑ i, f (T.code P (r+1) (v i)))/(Fintype.card I:ℝ) := by
    refine ((system e hc).unroll_integral _).trans ?_
    change (∑ x : I × Bool, f ((system e hc).unroll.code P (r+1) x)) /
      (Fintype.card (I × Bool):ℝ) = _
    simp only [← code he hc (le_refl _),Fintype.sum_prod_type,Fintype.sum_bool,
      Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
    simp only [sum_add_distrib]
    have hn : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
    field_simp;ring
  rw [heq];exact ha

end
end Bethe.Tree.Bipartite
