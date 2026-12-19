module

public import Capacity.Code

/-! Exact sparse description of the binary code. Unused dimensions
are fixed by unary constraints on individual bits. -/
@[expose] public section
namespace Capacity
open Finset
noncomputable section

namespace Net
variable {ι : Type} (N : Net ι)

theorem select_sub (w v : N.Sheet) (i : ι) :
    N.select (w-v) i = N.select w i - N.select v i := by
  funext a
  rcases a with ⟨l,x|y⟩ <;> rfl

theorem compatible_iff (K : N.Keys) (u v : N.Sheet) :
    N.Compatible K u v ↔ N.syndrome K u = N.syndrome K v ∧ N.pin u = N.pin v := by
  refine ⟨fun h ↦ ⟨N.syndrome_equal h,N.pins_equal h⟩,?_⟩
  rintro ⟨hs,hp⟩ i
  funext a
  rcases a with ⟨⟨⟨z,hz⟩,g⟩,b⟩|⟨l,j⟩
  · have he := congrFun hp (z,g)
    simp only [pin,hz,ite_false] at he
    cases b with
    | inl v => exact congrArg (fun w : N.P.Batch ↦ w.1 ⟨i,v⟩) he
    | inr v => exact congrArg (fun w : N.P.Batch ↦ w.2 ⟨i,v⟩) he
  have he := congrFun (congrFun hs l) ⟨i,j⟩
  simp only [syndrome,Ch.par,N.index_read] at he
  exact he

namespace Code
variable {N : Net ι} {M : ι → ℕ} (C : N.Code M)

theorem exact_range (w : N.Sheet) :
    w ∈ Set.range C.input ↔ N.Compatible C.K w C.d ∧ C.short w := by
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨C.same b,C.frozen b⟩
  rintro ⟨h0,h1⟩
  have he (i : ι) : ∃ b,(C.gen i).encode b = N.select (w-C.d) i := by
    refine ((C.gen i).exact_range _).mpr ?_
    rw [N.select_sub,map_sub,h0 i,sub_self]
    exact ⟨rfl,fun a ha ↦ sub_eq_zero.mpr (h1 i a ha)⟩
  choose b hb using he
  refine ⟨b,?_⟩
  rw [input,linear,funext hb,join_select,add_sub_cancel]

theorem unique (w : N.Sheet) (h0 : N.Compatible C.K w C.d) (h1 : C.short w) :
    ∃! b,C.input b = w := by
  obtain ⟨b,rfl⟩ := (C.exact_range w).mpr ⟨h0,h1⟩
  refine ⟨b,rfl,fun x he ↦ ?_⟩
  exact (C.recover_input x).symm.trans ((congrArg C.recover he).trans (C.recover_input b))

/-- Exactly the parity values, public initialization and unary tests
used in the sum-product recursion, with no residual global condition. -/
def accepts (w : N.Sheet) :=
  N.syndrome C.K w = N.syndrome C.K C.d ∧ N.pin w = N.pin C.d ∧
  (∀ l,C.side.visible l (w l).1 = true) ∧ (∀ l j,C.side.hidden l j ((w l).2 j) = true)

theorem graph (w : N.Sheet) : C.accepts w ↔ ∃! b,C.input b = w := by
  have he : C.accepts w ↔ N.Compatible C.K w C.d ∧ C.short w := by
    rw [N.compatible_iff,C.short_iff]
    simp only [accepts,side,Reveal.allow,decide_eq_true_eq,and_assoc]
  refine he.trans ⟨fun h ↦ C.unique w h.1 h.2,?_⟩
  rintro ⟨b,rfl,_⟩
  exact ⟨C.same b,C.frozen b⟩

end Code

theorem visible_slots (i : ι) (j : Fin (N.P.n i)) :
    Fintype.card {a : N.P.Label i // N.pick i true a = .inl j} = 16 := by
  let e : {a : N.P.Label i // N.pick i true a = .inl j} ≃ Fin 16 :=
    ⟨fun a ↦ a.val.2,fun b ↦ ⟨(j,b),rfl⟩,by
      rintro ⟨⟨k,b⟩,hk⟩
      have he : k = j := Sum.inl.inj hk
      subst k
      rfl,fun _ ↦ rfl⟩
  exact (Fintype.card_congr e).trans (Fintype.card_fin _)

theorem hidden_slots (i : ι) (j : Fin (N.P.k i)) :
    Fintype.card {a : N.P.Label i // N.pick i false a = .inr j} = 16*N.P.d := by
  let e : {a : N.P.Label i // N.pick i false a = .inr j} ≃ N.P.Inner := by
    refine ⟨fun a ↦ (N.P.split i a.val).2,fun b ↦ ⟨(N.P.split i).symm (j,b),?_⟩,?_,?_⟩
    · simp [pick]
    · intro a
      apply Subtype.ext
      apply (N.P.split i).injective
      rw [Equiv.apply_symm_apply]
      exact Prod.ext (Sum.inr.inj a.property).symm rfl
    intro b
    simp
  exact (Fintype.card_congr e).trans (Fintype.card_fin _)

end Net
end
end Capacity

