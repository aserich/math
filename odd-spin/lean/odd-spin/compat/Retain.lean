-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import Signs

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section


/-!
Coupling the independent Bernoulli and Poisson site laws.
The estimates apply to any permutation-invariant score with bounded
change under one addition. No fixed bound on the number of mark types.
-/

namespace Counts

variable {α β : Type}

structure Regular (G : List α → ℝ) (B : ℝ) : Prop where
  pos : 0 ≤ B
  order : ∀ {xs ys}, xs.Perm ys → G xs = G ys
  cost : ∀ a xs, |G (a::xs) - G xs| ≤ B
  zero : G [] = 0

def Lips (G : List α → ℝ) (B : ℝ) := ∀ a xs, |G (a::xs) - G xs| ≤ B
def Sym (G : List α → ℝ) := ∀ {xs ys}, xs.Perm ys → G xs = G ys

lemma weighted {r a b B : ℝ} (hr : 0 ≤ r) (hs : r ≤ 1) (ha : |a| ≤ B) (hb : |b| ≤ B) :
    |r*a+(1-r)*b| ≤ B := by
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hr,abs_of_nonneg (sub_nonneg.mpr hs)]
  nlinarith [mul_le_mul_of_nonneg_left ha hr,mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hs)]

lemma retention_const (r : ℝ) (xs : List α) (c : ℝ) :
    retain r xs (fun _ => c) = c := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [retain,show r*c+(1-r)*c=c by ring,ih]

lemma retention_add (r : ℝ) (xs : List α) (G H : List α → ℝ) :
    retain r xs (fun ys => G ys + H ys) = retain r xs G + retain r xs H := by
  induction xs generalizing G H with
  | nil => rfl
  | cons a xs ih =>
    rw [retain,retain,retain,← ih]
    congr 1; funext ys; ring

lemma retention_mul (r : ℝ) (xs : List α) (d : ℝ) (G : List α → ℝ) :
    retain r xs (fun ys => d*G ys) = d*retain r xs G := by
  induction xs generalizing G with
  | nil => rfl
  | cons a xs ih =>
    rw [retain,retain,← ih]
    congr 1; funext ys; ring

lemma retention_congr {r : ℝ} (hr : 0 ≤ r) (hs : r ≤ 1) (xs : List α)
    (G H : List α → ℝ) {B : ℝ} (h : ∀ ys, |G ys - H ys| ≤ B) :
    |retain r xs G - retain r xs H| ≤ B := by
  induction xs generalizing G H with
  | nil => exact h _
  | cons a xs ih =>
    rw [retain,retain]
    apply ih
    intro ys
    rw [add_sub_add_comm,← mul_sub,← mul_sub]
    exact weighted hr hs (h _) (h _)

lemma retention_rate {r t : ℝ} (hr : 0 ≤ r) (hs : r ≤ 1)
    (ht : 0 ≤ t) (hu : t ≤ 1) (xs : List α) (G : List α → ℝ) {B : ℝ}
    (ho : Sym G) (hg : Lips G B) :
    |retain r xs G - retain t xs G| ≤ xs.length * (|r-t| * B) := by
  induction xs generalizing G with
  | nil => simp [retain]
  | cons a xs ih =>
    let W := fun x (ys : List α) => x*G (a::ys) + (1-x)*G ys
    have hm : Sym (W t) := by
      intro vs ws h; unfold W; rw [ho h,ho (h.cons a)]
    have hb : Lips (W t) B := by
      intro b ys
      unfold W
      rw [add_sub_add_comm,← mul_sub,← mul_sub,ho (List.Perm.swap b a ys)]
      exact weighted ht hu (hg _ _) (hg _ _)
    have hd (ys) : |W r ys - W t ys| ≤ |r-t| * B := by
      rw [show W r ys-W t ys = (r-t)*(G (a::ys)-G ys) by unfold W; ring,abs_mul]
      exact mul_le_mul_of_nonneg_left (hg _ _) (abs_nonneg _)
    have hj := retention_congr hr hs xs _ _ hd
    change |retain r xs (W r) - retain t xs (W t)| ≤ _
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact (abs_sub_le _ _ _).trans (add_le_add hj (ih _ hm hb))

lemma retain_map (f : α → β) (r : ℝ) (xs : List α) (G : List β → ℝ) :
    retain r (xs.map f) G = retain r xs (fun ys => G (ys.map f)) := by
  induction xs generalizing G with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons, retain, ih]

lemma Regular.map {G : List β → ℝ} {B : ℝ} (h : Regular G B) (f : α → β) :
    Regular (fun xs => G (xs.map f)) B :=
  ⟨h.pos,fun h' => h.order (h'.map _),fun _ _ => h.cost _ _,h.zero⟩

end Counts

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
