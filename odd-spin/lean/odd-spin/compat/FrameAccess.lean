-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import FrameMean

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section


variable {L N : ℕ}

lemma embed_integral (s : (L N : ℕ) → Frame L N)
    (G : Tail L N → (Fin N → (s L N).β) → ℝ)
    (hi : Integrable (fun z : Roots L N => G z.2 (labels N z.1)) (P (embedFrame s) L N)) :
    (∫ z, G z.2 (labels N z.1) ∂P (embedFrame s) L N) =
      ∫ t, (FiniteLaw.pi (fun _ : Fin N => (s L N).law)).expect (G t) ∂auxLaw L N := by
  let ξ := rootLaw N (fun _ => ((s L N).law.asProbability storeMark).toMeasure)
  let μ := ξ.prod (auxLaw L N)
  let H := fun z : RootPath ℝ N × Tail L N => G z.2 (labels N z.1)
  have he : Integrable H μ := hi
  change (∫ z, H z ∂ξ.prod (auxLaw L N)) = _
  rw [integral_prod_symm H he]
  exact integral_congr_ae (ae_of_all _ fun t => unpack _ (G t))

lemma avg_eq (s : (L N : ℕ) → Frame L N) (L N : ℕ) (u : Kind L → ℝ) :
    pressure (embedFrame s) L N u = avg (s L N) u := by
  let S := s L N
  let G := fun (t : Tail L N) z => view S u t (S.H z)
  let ξ := rootLaw N (fun _ => (S.law.asProbability storeMark).toMeasure)
  let B := ∑ a : Fin N → S.β, |backwardLog _ S.tower (gridExponents L) (S.H a)|
  apply embed_integral s G
  have hi : Integrable (fun z : Roots L N => B + population z.2) (P (embedFrame s) L N) :=
    (integrable_const B).add ((aux_population L N).1.comp_snd ξ)
  apply hi.mono' (sample_measurable (embedFrame s) L N u).aestronglyMeasurable
  apply ae_of_all
  intro z
  let a := labels (β := S.β) N z.1
  change ‖view S u z.2 (S.H a)‖ ≤ B + population z.2
  rw [Real.norm_eq_abs,add_comm]
  exact sub_le_iff_le_add.mp ((sub_le_sub_left
    (Finset.single_le_sum (fun x _ => abs_nonneg (backwardLog _ S.tower
      (gridExponents L) (S.H x))) (Finset.mem_univ a)) _).trans
    ((abs_sub_abs_le_abs_sub _ _).trans (view_diff S u z.2 a)))

def Peak (S : Frame L N) (u : Kind L → ℝ) : Prop :=
  u ∈ Box L ∧ ∀ v ∈ Box L, avg S v - penalty L N v ≤ avg S u - penalty L N u

def Room (S : Frame L N) (u : Kind L → ℝ) (D : ℝ) : Prop :=
  u ∈ Box L ∧ ∀ v ∈ Box L, avg S v - penalty L N v ≤
    avg S u - penalty L N u + D * Real.sqrt N

def emptyTower (α : Type) [Fintype α] [Nonempty α] : (L : ℕ) → KernelTower α L
  | 0 => ()
  | L+1 => (FiniteLaw.uniform,fun _ => emptyTower α L)

def lastBit : (L : ℕ) → FinitePath Spin (L+1) → Spin
  | 0, x => x.1
  | L+1, x => lastBit L x.2

lemma bit_both (L : ℕ) : Both L (emptyTower Spin (L+1)) (lastBit L) := by
  induction L with
  | zero =>
    refine ⟨⟨false,?_,?_⟩,⟨true,?_,?_⟩⟩ <;> norm_num [emptyTower,lastBit,FiniteLaw.uniform,spin]
  | succ L ih => exact fun _ => ih

def blank (L N : ℕ) : Frame L N where
  Ω := Spin
  β := Unit
  tower := emptyTower _ (L+1)
  spinAt _ := lastBit L
  law := unitLaw
  H _ _ := 0
  sees _ := bit_both L

def place (S : Frame L N) (l n : ℕ) : Frame l n :=
  if hl : L = l then
    if hn : N = n then hl ▸ hn ▸ S else blank l n
  else blank l n

@[simp] lemma place_self (S : Frame L N) : place S L N = S := by simp [place]

theorem exists_peak (S : Frame L N) {C : ℝ} (hc : Stable S C) :
    ∃ u, Peak S u := by
  have hc' : Stable (place S L N) C := by rw [place_self]; exact hc
  obtain ⟨u,hb,hm⟩ := exists_maximum _ _ _ (embed_ctrl (place S) hc')
  refine ⟨u,hb,fun v hv => ?_⟩
  have hh : pressure (embedFrame (place S)) L N v - penalty L N v ≤
      pressure (embedFrame (place S)) L N u - penalty L N u := hm hv
  rw [avg_eq,avg_eq,place_self] at hh
  exact hh

lemma blank_ctrl (L N : ℕ) {C : ℝ} (hc : 0 ≤ C) :
    Controlled (embedFrame blank) L N C := by
  apply embed_ctrl
  exact ⟨hc,fun _ _ _ _ => by simpa [blank] using hc⟩

lemma room_near (s : (L N : ℕ) → Frame L N) {u : Kind L → ℝ} {D : ℝ}
    (h : Room (s L N) u D) : AlmostMax (embedFrame s) L N u D := by
  refine ⟨h.1,fun v hv => ?_⟩
  rw [avg_eq,avg_eq]
  exact h.2 v hv

end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
