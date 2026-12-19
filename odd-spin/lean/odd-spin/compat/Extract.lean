-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import Reference

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section

variable {κ : Type} [Fintype κ] [Nonempty κ]


namespace Counts

variable {α : Type} [Fintype α] {p b N : ℕ}

lemma sampling_cells (P : FiniteLaw α) (xs : List (Cell N b)) (hn : xs.Nodup)
    (G : List α → ℝ) :
    (iid N b P).expect (fun z => G (xs.map (fetch z))) = sampling P xs.length G := by
  induction xs generalizing G with
  | nil => exact FiniteLaw.expect_const _ (G [])
  | cons i xs ih =>
    rw [List.nodup_cons] at hn
    let W := fun (z : Stock N b α) d => G (d::xs.map (fetch z))
    have hg (z d e) : W (refill z i d) e = W z e := by
      unfold W
      have hh : xs.map (fetch (refill z i d)) = xs.map (fetch z) :=
        List.map_congr_left (fun j hj => fetch_other z (i := i) (j := j) (fun he => hn.1 (he ▸ hj)) d)
      rw [hh]
    refine (fresh _ i W hg).trans ?_
    rw [FiniteLaw.expect_comm,List.length_cons,sampling]
    exact P.expect_congr fun d => ih hn.2 (fun ys => G (d::ys))

lemma sampling_all (P : FiniteLaw α) (G : List α → ℝ) (N b : ℕ) :
    (iid N b P).expect (fun z => G (Finset.univ.toList.map (fetch z))) =
      sampling P (N*b) G := by
  rw [sampling_cells P _ (Finset.nodup_toList _),Finset.length_toList,
    Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]

abbrev Bond (κ : Type) (N p : ℕ) := κ × (Fin (p+1) → Site N)

def bondLaw (N p : ℕ) : FiniteLaw (Bond κ N p) :=
  FiniteLaw.uniform.bind (fun _ => FiniteLaw.uniform)

def live : List (Draw κ N p) → List (Bond κ N p)
  | [] => []
  | d::ds => if d.real then (d.sign,d.edge)::live ds else live ds

def cost (F : Table κ p) (σ : Config N) (a : Bond κ N p) := F a.1 (fun j => σ (a.2 j))

def pressureList (F : Table κ p) (xs : List (Bond κ N p)) :=
  FiniteLaw.uniform.logMean 1 (fun σ => (xs.map (cost F σ)).sum)

omit [Fintype κ] [Nonempty κ] in
lemma pressure_regular (N : ℕ) (F : Table κ p) {B : ℝ} (hb : 0 ≤ B)
    (hf : ∀ e s, |F e s| ≤ B) :
    Regular (pressureList (N := N) F) B := by
  refine ⟨hb,?_,?_,?_⟩
  · intro xs ys h
    exact congrArg (FiniteLaw.uniform.logMean 1) (funext fun σ => (h.map (cost F σ)).sum_eq)
  · intro a xs
    apply FiniteLaw.logMean_stability _ (by norm_num)
    intro σ
    rw [List.map_cons,List.sum_cons,add_sub_cancel_right]
    exact hf _ _
  · simp [pressureList,FiniteLaw.logMean_const]

omit [Fintype κ] [Nonempty κ] in
lemma active_sum (F : Table κ p) (σ : Config N) (ds : List (Draw κ N p)) :
    ((live ds).map (cost F σ)).sum = (ds.map (fun d => tableCost F d σ)).sum := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    by_cases h : d.real <;> simp [live,h,tableCost,cost] at * <;> simp [ih]

omit [Fintype κ] [Nonempty κ] in
lemma unroll_graph (F : Table κ p) (z : Supply κ N b p) :
    logGraph F z = pressureList F (live (Finset.univ.toList.map (fetch z))) := by
  have he (σ : Config N) :
      ((live (Finset.univ.toList.map (fetch z))).map (cost F σ)).sum =
        ∑ i : Cell N b, tableCost F (fetch z i) σ := by
    rw [active_sum,List.map_map,← List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset]
    rfl
  simp only [pressureList,FiniteLaw.logMean,FiniteLaw.expMoment,one_mul,div_one,he,logGraph]

lemma graph_sampling (R : Rate p) (F : Table κ p) (N b : ℕ) :
    graph R F N b = sampling (drawLaw R N) (N*b) (fun ds => pressureList F (live ds)) := by
  rw [← sampling_all]
  exact FiniteLaw.expect_congr _ (unroll_graph F)

end Counts

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
