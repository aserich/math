-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import Allocation

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section

variable {κ : Type} [Fintype κ] [Nonempty κ]

variable {p b L N : ℕ}


def thin (r : ℝ) :
    List (control L p) → (List (Message κ L p) → ℝ) → ℝ
  | [], G => G []
  | v::vs, G => thin r vs (fun xs => r * coinMean (fun e => G ((v,e)::xs)) + (1-r)*G xs)

lemma site_mean (j : Site N) (hn : 0 < N) (f a : ℝ) :
    (FiniteLaw.uniform.expect (fun i : Site N => if j=i then f else a)) - a = (f-a)/N := by
  let g := fun i : Site N => if j=i then f else a
  have hh : (fun i => g i - a) = fun i => if j=i then f-a else 0 := by
    funext i; unfold g; split_ifs <;> simp
  change FiniteLaw.uniform.expect g - _ = _
  rw [← FiniteLaw.expect_const (FiniteLaw.uniform : FiniteLaw (Site N)) a,
    ← FiniteLaw.expect_sub,hh,FiniteLaw.expect_uniform]
  simp [Site,max_eq_left (show 1 ≤ N from hn)]

lemma routed_mean (R : Rate p) (j : Site N) (hn : 0 < N) (v : control L p)
    (xs : List (Message κ L p)) (G : List (Message κ L p) → ℝ) :
    (drawLaw R N).expect (fun d => G (sendTo d j v xs)) =
    R.u/N * coinMean (fun e => G ((v,e)::xs)) + (1-R.u/N)*G xs := by
  let g := fun e (i : Site N) => if j=i then G ((v,e)::xs) else G xs
  have he (d : Draw κ N p) : G (sendTo d j v xs) =
      if d.lit then g d.sign d.site else G xs := by
    unfold sendTo g routed
    by_cases h : d.lit <;> by_cases hj : j=d.site <;> simp [h,hj]
  rw [funext he]
  have hh := lit_mean R g (G xs)
  have he' (e) : FiniteLaw.uniform.expect (g e) - G xs = (G ((v,e)::xs) - G xs)/N :=
    site_mean j hn _ _
  have ht := FiniteLaw.expect_congr FiniteLaw.uniform he'
  rw [FiniteLaw.expect_sub,FiniteLaw.expect_const,FiniteLaw.expect_div,FiniteLaw.expect_sub,
    FiniteLaw.expect_const] at ht
  unfold coinMean at hh ⊢
  linear_combination hh + R.u*ht

omit [Fintype κ] [Nonempty κ] in
lemma messages_other (z : Supply κ N b p) (j : Site N) (xs : Pathway L N b p)
    {i : Cell N b} (hi : i ∉ xs.map Prod.fst) (d : Draw κ N p) :
    messages (refill z i d) j xs = messages z j xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨k,v⟩ := a
    simp only [List.map_cons,List.mem_cons,not_or] at hi
    rw [messages,messages,fetch_other z (Ne.symm hi.1),ih hi.2]

lemma average_thin (R : Rate p) (j : Site N) (hn : 0 < N)
    (xs : Pathway L N b p) (hh : (xs.map Prod.fst).Nodup)
    (G : List (Message κ L p) → ℝ) :
    (iid N b (drawLaw R N)).expect (fun z => G (messages z j xs)) =
    thin (R.u/N) (xs.map Prod.snd) G := by
  induction xs generalizing G with
  | nil => exact FiniteLaw.expect_const (iid N b (drawLaw R N)) (G [])
  | cons a xs ih =>
    obtain ⟨i,v⟩ := a
    rw [List.map_cons,List.nodup_cons] at hh
    let W := fun (z : Supply κ N b p) d => G (sendTo d j v (messages z j xs))
    have hg (z d e) : W (refill z i d) e = W z e := by
      unfold W; rw [messages_other z j xs hh.1]
    refine (fresh _ i W hg).trans ?_
    dsimp only [W]
    simp_rw [routed_mean R j hn v]
    rw [List.map_cons,thin]
    exact ih hh.2 (fun ys => R.u/N*coinMean (fun e => G ((v,e)::ys)) + (1-R.u/N)* G ys)

theorem terminal_endpoint (R : Rate p) (F : Table κ p) (hn : 0 < N)
    {xs : Pathway L N b p} (hh : Fits Finset.univ xs) :
    plain ((play F (bare L N b p) xs).frame R) =
    (N:ℝ) * thin (R.u/N) (xs.map Prod.snd) (star F) := by
  rw [split_plain]
  simp_rw [fun j => average_thin R j hn xs hh.nodup.1 (star F)]
  simp [Site,max_eq_left (show 1 ≤ N from hn)]

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
