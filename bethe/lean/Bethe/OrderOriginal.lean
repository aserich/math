module
public import Bethe.OrderFinite
public import Bethe.PaperTree

@[expose] public section
namespace Bethe.Net.Bond
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c W : ℝ} {a b : Net c W} {i j k p : ℕ}

variable {l m : List ℕ} {d : Option ℕ} {z : Hue}
variable {u : Tape} {w : Labels.Ω} {L : Law c W} {r : ℕ}


open OrderBall OrderBall.Record
namespace Direct

def admissible (u : Tape) := ∀ j, UnitProb (u j).1 ∧ UnitProb (u j).2

theorem admissible_ae : ∀ᵐ u ∂random, admissible u := by
  refine ae_all_iff.mpr fun j => ?_
  have h : MeasurePreserving (fun u : Tape => u j) random Labels.labelLaw :=
    ⟨measurable_pi_apply _,Measure.infinitePi_map_eval _ _⟩
  exact h.quasiMeasurePreserving.ae
    (((measurePreserving_fst (ν:=Labels.unitLaw)).quasiMeasurePreserving.ae Labels.unit_ae).and
    ((measurePreserving_snd (μ:=Labels.unitLaw)).quasiMeasurePreserving.ae Labels.unit_ae))

theorem valid_branch (a : Net c W) (hu : admissible u) (i j : ℕ) :
    Valid W (branch a u i j) := by
  intro l
  induction l generalizing i j with
  | nil => exact ⟨a.hb _,fun k => ⟨a.hw _ _,hu _⟩⟩
  | cons k l ih => exact ih k i

variable (R : Rule r)

theorem read_prob (a : Net c W) (hu : admissible u) (i j : ℕ) :
    probability (restrict W R).extend a u i j = probability R a u i j :=
  read_value R (x:=view a u i j) ⟨a.hw i j,hu _⟩ (valid_branch a hu _ _) (valid_branch a hu _ _)

theorem read_open (a : Net c W) (hu : admissible u) :
    openGraph (restrict W R).extend a u = openGraph R a u := by
  have he : pruned (restrict W R).extend a u = pruned R a u := by
    funext i
    ext j
    rw [pruned,pruned,mem_filter,mem_filter,kept,kept,read_prob R a hu]
  unfold openGraph
  congr 1

/-- Deleting all coordinates not visible to the rule leaves the
extended score unchanged, including the case of infinite mean loss. -/
theorem read_score (L : Law c W) : V (restrict W R).extend L = V R L := by
  have ha : ∀ᵐ v ∂experiment L, admissible v.2 :=
    (measurePreserving_snd (μ:=L.μ)).quasiMeasurePreserving.ae admissible_ae
  unfold V Tree.extendedPair Tree.edgeLoss
  refine congrArg₂ (fun (t : ℝ) (s : ℝ≥0∞) => (t:EReal) - s)
    (integral_congr_ae (ha.mono fun v hv => ?_)) (lintegral_congr_ae (ha.mono fun v hv => ?_))
  · simp only [vertex,observed,read_open R v.1.1 hv]
  simp only [incident,read_prob R v.1.1 hv]

theorem finite_values (L : Law c W) :
    {z : EReal | ∃ r, ∃ p : Record.Policy W r, z = V p.extend L} = values L := by
  ext z
  constructor
  · rintro ⟨r,p,rfl⟩;exact ⟨r,p.extend,rfl⟩
  rintro ⟨r,Q,rfl⟩
  exact ⟨r,restrict W Q,(read_score Q L).symm⟩

/-- Theorem 2 with policies on finite observations only, valued in
the closed probability interval, and the original graph score. -/
theorem finite_order (L : Law c W) (hc : 0 < c) :
    sSup {z : EReal | ∃ r, ∃ p : Record.Policy W r, z = V p.extend L} = Paper.B hc L.μ := by
  rw [finite_values,formula _ hc,Paper.B_eq]

end Direct
end
end Bethe.Net.Bond
