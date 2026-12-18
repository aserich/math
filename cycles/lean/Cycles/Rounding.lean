module
public import Cycles.Marked

@[expose] public section
namespace Cycles
noncomputable section
open Finset Real
open scoped Classical

def Mesh (S : Finset ℝ) (D ε : ℝ) :=
  ∀ x : ℝ, |x| ≤ D → ∃ t ∈ S, x-ε < t ∧ t < x

structure GridBox where
  S : Finset ℝ
  d : ℕ
  D : ℝ

namespace GridBox
variable (g : GridBox) {b : ℕ} (a c : Interaction b)

def Good : Prop := a.arity ≤ g.d ∧ (∀ x, |a.φ x| ≤ g.D) ∧ Attractive a.φ

def Same : Prop :=
  a.arity = c.arity ∧ ∀ u t, t ∈ g.S → (a.eval u ≤ t ↔ c.eval u ≤ t)

def cell (c : Interaction b) : Prop := g.Good c ∧ g.Same a c

/-- Representatives are selected inside the admissible set. Entrywise
rounding need not preserve supermodularity. -/
def rep := if h : ∃ c, g.cell a c then h.choose else a

theorem arity : (g.rep a).arity = a.arity := by
  unfold rep; split
  next h => exact h.choose_spec.2.1.symm
  next => rfl

variable {g a c}

theorem has_cell (h : g.Good a) : ∃ c, g.cell a c :=
  ⟨a,h,rfl,fun _ _ _ => Iff.rfl⟩

theorem rep_cell (h : g.Good a) : g.cell a (g.rep a) := by
  rw [rep,dite_eq_left (has_cell h)]
  exact (has_cell h).choose_spec

theorem Same.symm (h : g.Same a c) : g.Same c a :=
  ⟨h.1.symm, fun u t ht => (h.2 u t ht).symm⟩

theorem Same.trans {e : Interaction b} (h : g.Same a c) (h' : g.Same c e) : g.Same a e :=
  ⟨h.1.trans h'.1, fun u t ht => (h.2 u t ht).trans (h'.2 u t ht)⟩

theorem choice_eq {X : Type} {P Q : X → Prop} (h : ∃ x, P x) (k : ∃ x, Q x)
    (e : P = Q) : h.choose = k.choose := by subst Q; rfl

theorem rep_eq (ha : g.Good a) (h : g.Same a c) : g.rep a = g.rep c := by
  have hc : ∃ e, g.cell c e := ⟨a,ha,h.symm⟩
  rw [rep,rep,dite_eq_left (has_cell ha),dite_eq_left hc]
  apply choice_eq
  funext e
  exact propext ⟨fun k => ⟨k.1,h.symm.trans k.2⟩, fun k => ⟨k.1,h.trans k.2⟩⟩

theorem rep_close {ε : ℝ} (ha : g.Good a) (he : Mesh g.S g.D ε) :
    Interaction.Close ε a (g.rep a) := by
  obtain ⟨hr,hs⟩ := rep_cell ha
  refine ⟨hs.1,fun u => abs_sub_le_iff.mpr ?_⟩
  obtain ⟨t,ht,ht',ht''⟩ := he (a.eval u) (ha.2.1 _)
  obtain ⟨v,hv,hv',hv''⟩ := he ((g.rep a).eval u) (hr.2.1 _)
  have h1 := mt (hs.2 u t ht).mpr ht''.not_ge
  have h2 := mt (hs.2 u v hv).mp hv''.not_ge
  constructor <;> linarith

abbrev Code (g : GridBox) (b : ℕ) :=
  Fin (g.d+1) × ((Fin g.d → Spin b) → ↥g.S → Bool)

def code (g : GridBox) (a : Interaction b) : g.Code b :=
  (⟨min a.arity g.d, Nat.lt_succ_of_le (min_le_right ..)⟩,fun u t =>
    decide (a.eval (fun p => if h : p < g.d then u ⟨p,h⟩ else 0) ≤ t.val))

theorem decode (ha : g.Good a) (hc : g.Good c) (h : g.code a = g.code c) : g.Same a c := by
  constructor
  · simpa only [code,min_eq_left ha.1,min_eq_left hc.1] using congrArg (fun x => x.1.val) h
  intro u t ht
  let v : Fin g.d → Spin b := fun i => u i.val
  let w (p : ℕ) := if h : p < g.d then v ⟨p,h⟩ else 0
  have hw (e : Interaction b) (he : g.Good e) : e.eval w = e.eval u := by
    unfold Interaction.eval; congr 1; funext i
    exact dite_eq_left (i.isLt.trans_le he.1)
  have he : decide (a.eval w ≤ t) = decide (c.eval w ≤ t) :=
    congrArg (fun x => x.2 v ⟨t,ht⟩) h
  simpa only [hw a ha,hw c hc,decide_eq_decide] using he

theorem finite_reps (g : GridBox) (b : ℕ) :
    (g.rep '' {a : Interaction b | g.Good a}).Finite := by
  refine Set.Finite.of_injOn (f := g.code) (t := Set.univ) (fun _ _ => Set.mem_univ _) ?_
    Set.finite_univ
  rintro _ ⟨a,ha,rfl⟩ _ ⟨c,hc,rfl⟩ he
  have ra := rep_cell ha
  have rc := rep_cell hc
  exact rep_eq ha (ra.2.trans ((decode ra.1 rc.1 he).trans rc.2.symm))

end GridBox
end
end Cycles
