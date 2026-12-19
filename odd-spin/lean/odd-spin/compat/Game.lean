-- Lean 4.36.0 port of the finite-game proof. See compat/README.md.
module
public import Coupling

@[expose] public section


namespace OAI.DilutedSpinGlass.UniversalDictionary.Flexible

open _root_.MeasureTheory _root_.OAI.MeasureTheory ProbabilityTheory HeterogeneousMarks PhysicalRoot
open KernelTower PrescribedTree ConcreteReservoir Filter Set
open scoped NNReal BigOperators Topology

set_option autoImplicit false

namespace Replacement
noncomputable section

variable {κ : Type} [Fintype κ] [Nonempty κ]


open Counts

variable {p b L N : ℕ}

def density (R : Rate p) (b : ℕ) : ℝ≥0 := ⟨R.r * b, mul_nonneg R.positive.le (by positivity)⟩

def intensity (p : ℕ) (d : ℝ≥0) : ℝ≥0 := (p+1:ℝ≥0) * d

lemma intensity_coe (R : Rate p) (b : ℕ) : (intensity p (density R b):ℝ) = R.u * b := by
  unfold intensity
  rw [NNReal.coe_mul,NNReal.coe_add,NNReal.coe_natCast,NNReal.coe_one]
  exact (mul_assoc ((p:ℝ)+1) R.r b).symm

/-- A distribution on a finite list of prescribed marks. The list length
is unrestricted and may depend on the comparison system. -/
structure Menu (L p : ℕ) where
  n : ℕ
  law : FiniteLaw (Fin n)
  v : Fin n → control L p

def siteVal (d : ℝ≥0) (F : Table κ p) (M : Menu L p) :=
  randomLength (intensity p d) M.law (fun xs => fairStar F (xs.map M.v))

def fieldVal (F : Table κ p) (q : Hierarchy (L+1)) (M : Menu L p) :=
  M.law.expect (fun i => field F q (M.v i))

/-- The expected one-site pressure minus the reference cost of the new
factors plus the reference cost of the original factors. Uniform spin laws
at every physical site, arbitrary signed log-tables and no message normalization. -/
def game (d : ℝ≥0) (F : Table κ p) (q : Hierarchy (L+1)) (M : Menu L p) :=
  siteVal d F M - (intensity p d:ℝ) * fieldVal F q M + (d:ℝ)*edge F q

lemma star_regular (L : ℕ) (F : Table κ p) {B : ℝ} (hb : 0 ≤ B)
    (hf : ∀ e s, |F e s| ≤ B) :
    Regular (fairStar (L := L) F) B :=
  ⟨hb,fair_perm F,fair_step F hf,star_empty F⟩

def empirical (vs : List (control L p)) (h : 0 < vs.length) : Menu L p :=
  letI : NeZero vs.length := ⟨h.ne'⟩
  ⟨vs.length,FiniteLaw.uniform,vs.get⟩

lemma empirical_field (F : Table κ p) (q : Hierarchy (L+1)) (xs : Pathway L N b p)
    (h : 0 < (xs.map Prod.snd).length) :
    fieldVal F q (empirical _ h) = charge F q xs / xs.length := by
  let _ : NeZero (xs.map Prod.snd).length := ⟨h.ne'⟩
  dsimp only [fieldVal,empirical]
  rw [FiniteLaw.expect_uniform,Fintype.card_fin,← List.sum_ofFn,List.ofFn_eq_map]
  let vs := xs.map Prod.snd
  have he : (List.finRange vs.length).map (fun i => field F q (vs.get i)) =
      xs.map (fun x => field F q x.2) := by
    rw [← Function.comp_def (f := field F q) (g := vs.get),← List.map_map,List.map_get_finRange]
    simp [vs]
  rw [he,List.length_map]
  rfl

lemma empirical_site (R : Rate p) (F : Table κ p) {B : ℝ} (hb : 0 ≤ B)
    (hf : ∀ e s, |F e s| ≤ B) (hn : 0 < N)
    (vs : List (control L p)) (h : 0 < vs.length) (hl : vs.length = N*b) :
    |thin (R.u/N) vs (star F) - siteVal (density R b) F (empirical vs h)| ≤
     2*B*b*R.u^2/N := by
  let _ : NeZero vs.length := ⟨h.ne'⟩
  let r : ℝ≥0 := ⟨R.u/N,div_nonneg R.u_pos.le (by positivity)⟩
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  have hr : (r:ℝ) ≤ 1 := by
    change R.u/N ≤ 1
    rw [div_le_iff₀ hn',one_mul]
    exact R.max.trans (by exact_mod_cast hn)
  have he : r * vs.length = intensity p (density R b) := by
    apply NNReal.eq
    rw [NNReal.coe_mul,NNReal.coe_natCast,hl,Nat.cast_mul,intensity_coe]
    change R.u/N * (N*b:ℝ) = _
    field_simp
  have hz := poisson_site (List.toFinset_finRange vs.length) (List.nodup_finRange _) hr
    ((star_regular L F hb hf).map vs.get)
  rw [Fintype.card_fin,← retain_map,List.map_get_finRange,he] at hz
  rw [sign_retain]
  refine hz.trans (le_of_eq ?_)
  rw [hl,Nat.cast_mul]
  change 2*B*(N*b:ℝ)*(R.u/N)^2 = _
  field_simp


end
end Replacement

end OAI.DilutedSpinGlass.UniversalDictionary.Flexible
