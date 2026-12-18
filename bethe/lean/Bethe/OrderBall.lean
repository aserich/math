module
public import Bethe.Question
public import Bethe.Stem

@[expose] public section
namespace Bethe.OrderBall
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

open Labels

/-- A bond with real weight, priority and private uniform. -/
abbrev Mark := ℝ × Pair

/-- At each finite address we store a field, a finite set of forward
incidences and the bonds leaving that vertex. Padding at addresses not
used by the ball plays no part in the isomorphism test. -/
abbrev Branch := List ℕ → ℝ × Finset ℕ × (ℕ → Mark)

/-- Central bond and its two outward trees. -/
abbrev Input := Mark × Branch × Branch

def field (A : Branch) := (A []).1
def sons (A : Branch) := (A []).2.1
def bond (A : Branch) := (A []).2.2
def next (A : Branch) (i : ℕ) : Branch := fun l => A (i::l)

/-- Exactly the data available from one bond before time τ. -/
def Seen (τ : ℝ) (u v : Mark) :=
  u.1 = v.1 ∧ u.2.1 = v.2.1 ∧ (u.2.1 < τ → u.2.2 = v.2.2)

/-- A rooted incidence-preserving isomorphism to depth r. At depth
zero only the vertex field is retained. -/
def Match (τ : ℝ) : ℕ → Branch → Branch → Prop
  | 0,A,B => field A = field B
  | r+1,A,B => field A = field B ∧ ∃ e : ↥(sons A) ≃ ↥(sons B), ∀ i,
      Seen τ (bond A i.val) (bond B (e i).val) ∧
        Match τ r (next A i.val) (next B (e i).val)

def Both (R : Branch → Branch → Prop) (x y : Input) :=
  R x.2.1 y.2.1 ∧ R x.2.2 y.2.2 ∨ R x.2.1 y.2.2 ∧ R x.2.2 y.2.1

/-- Unoriented edge ball of radius r in the line graph, including
the original incidences. The central uniform is hidden. -/
def Same (r : ℕ) (x y : Input) :=
  Seen x.1.2.1 x.1 y.1 ∧ Both (Match x.1.2.1 r) x y

/-- Ordinary Borel rules. Invariance ignores the labelling, unused
coordinates, and *all* uniform tosses at or after the central priority. -/
structure Rule (r : ℕ) where
  p : Input → ℝ
  measurable : Measurable p
  invariant : ∀ {x y}, Same r x y → p x = p y
  range : ∀ x, UnitProb (p x)
  zero : ∀ x, x.1.1 = 0 → p x = 0

def tag (D : Scope) (τ : ℝ) (u : Mark) :=
  D.tag (D.bin τ) (D.P.mark u.1) u.2

def code (D : Scope) (τ : ℝ) : ℕ → Branch → ℕ
  | 0,A => D.P.mark (field A)
  | r+1,A => number (D.P.mark (field A),bag fun i : sons A =>
      (tag D τ (bond A i.val),code D τ r (next A i.val)))

def records (D : Scope) (τ : ℝ) (r : ℕ) (A B : Branch) :=
  code D τ r A = code D τ r B

def observe (D : Scope) (r : ℕ) (x : Input) :=
  let t := x.1.2.1
  let a := code D t r x.2.1
  let b := code D t r x.2.2
  number (tag D t x.1,min a b,max a b)

variable {A B : Branch} {x y : Input} {D : Scope} {τ σ : ℝ} {r k : ℕ} {u v : Mark}

theorem records_step : records D τ (r+1) A B ↔
    D.P.mark (field A) = D.P.mark (field B) ∧
    ∃ e : ↥(sons A) ≃ ↥(sons B), ∀ i,
      tag D τ (bond A i.val) = tag D τ (bond B (e i).val) ∧
        records D τ r (next A i.val) (next B (e i).val) := by
  rw [records,code,code,number_inj.eq_iff,Prod.mk.injEq,bag_equiv]
  simp only [Prod.mk.injEq,records]

theorem tag_bin (e : tag D τ u = tag D σ v) : D.bin u.2.1 = D.bin v.2.1 :=
  (Prod.mk.inj (Prod.mk.inj (number_inj e)).2).1

theorem code_bin (h : D.bin τ = D.bin σ) : code D τ r A = code D σ r A := by
  induction r generalizing A with
  | zero => rfl
  | succ r ih =>
    rw [code,code]
    simp only [tag,h,ih]

theorem observe_iff : observe D r x = observe D r y ↔
    tag D x.1.2.1 x.1 = tag D y.1.2.1 y.1 ∧
    Both (records D x.1.2.1 r) x y := by
  simp only [observe,number_inj.eq_iff,Prod.mk.injEq]
  apply and_congr_right
  intro h
  simp only [Both,records,code_bin (tag_bin h)]
  omega

end
end Bethe.OrderBall
