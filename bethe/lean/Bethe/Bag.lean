module
public import Bethe.World

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal


section
variable {A B C : Type} [Fintype A] [Fintype B]

def bag (f : A → C) : Multiset C := (univ : Finset A).val.map f

theorem count_bag [DecidableEq C] (f : A → C) (c : C) :
    (bag f).count c = Fintype.card {i // f i = c} := by
  rw [bag,Multiset.count_map,Fintype.card_subtype]
  simp_rw [eq_comm (a:=c)]
  rfl

theorem bag_equiv {f : A → C} {g : B → C} :
    bag f = bag g ↔ ∃ e : A ≃ B, ∀ i, f i = g (e i) := by
  constructor
  · intro h
    have hh (c : C) : Fintype.card {i // f i = c} = Fintype.card {i // g i = c} := by
      exact (count_bag f c).symm.trans ((congrArg (Multiset.count c) h).trans (count_bag g c))
    let e (c : C) := Fintype.equivOfCardEq (hh c)
    exact ⟨Equiv.ofFiberEquiv e,fun i => (Equiv.ofFiberEquiv_map e i).symm⟩
  rintro ⟨e,he⟩
  exact Multiset.map_eq_map_of_bij_of_nodup f g univ.nodup univ.nodup (fun a _ => e a)
    (fun a _ => mem_univ _) (fun _ _ _ _ h => e.injective h)
    (fun b _ => ⟨e.symm b,mem_univ _,e.apply_symm_apply b⟩) fun a _ => he a

theorem bag_mem {f : A → C} {c : C} : c ∈ bag f ↔ ∃ i, f i = c := by simp [bag]

@[simp] theorem bag_card (f : A → C) : (bag f).card = Fintype.card A := by simp [bag]

theorem finite_bags {s : Set C} (hs : s.Finite) (d : ℕ) :
    {m : Multiset C | m.card ≤ d ∧ ∀ c ∈ m, c ∈ s}.Finite := by
  induction d with
  | zero =>
    apply (Set.finite_singleton (0 : Multiset C)).subset
    rintro m ⟨h,_⟩;simpa using h
  | succ d ih =>
    apply ((Set.finite_singleton (0 : Multiset C)).union
      ((hs.prod ih).image (fun x => x.1 ::ₘ x.2))).subset
    rintro m ⟨h,h'⟩
    induction m using Multiset.induction_on with
    | empty => exact .inl rfl
    | cons x m _ =>
      rw [Multiset.card_cons] at h
      exact .inr ⟨(x,m),⟨h' _ (Multiset.mem_cons_self ..),
        Nat.le_of_succ_le_succ h,fun c hc => h' c (Multiset.mem_cons_of_mem hc)⟩,rfl⟩

end

/-- A countable code for the multiset of a finite port star. -/
def number {A : Type} [Countable A] : A → ℕ := (Countable.exists_injective_nat A).choose

theorem number_inj {A : Type} [Countable A] : Function.Injective (number (A:=A)) :=
  (Countable.exists_injective_nat A).choose_spec

theorem meas_bag {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [Countable B]
    [MeasurableSingletonClass B] [MeasurableSpace C] [Countable C] [MeasurableSingletonClass C]
    {F : A → Finset ℕ} {f : A → ℕ → B} {c : A → C} (hF : Measurable F) (hc : Measurable c)
    (hf : ∀ i, Measurable fun v => f v i) :
    Measurable (fun v => number (c v,bag (fun i : F v => f v i.val))) := by
  refine meas_select (f:=fun v (s : Finset ℕ) => number (c v,bag (fun i : s => f v i.val)))
    (fun s => ?_) hF
  refine meas_discrete (fun z : C × (s → B) => number (z.1,bag z.2))
    (hc.prodMk (Measurable.of_eval (fun i : s => hf i.val)))

end
end Bethe
