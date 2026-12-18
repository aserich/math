module
public import Selection.Slopes

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Q : Type} [Fintype Q] {n k : ℕ} {a b C D I M t : ℝ} {p : Dist Q}
  {W : (Fin k → Q) → ℝ} {L : Rate Q} {R : Rate (Config Q n)}
variable {q : Dist (Config Q n)} {ρ : Trial (Config Q n)} {v : Q → ℝ}
variable {K : Rate Q} {N m d : ℕ} {h δ s : ℝ}
variable {J : Type} [Fintype J] {V : J → Q → ℝ} {ε T : ℝ} {μ ν : Trial Q}

def probes (V : J → Q → ℝ) (x : J → ℝ) : Rate Q :=
  ∑ i, x i • point (V i)

section
omit [Fintype Q]

theorem probes_apply (V : J → Q → ℝ) (x : J → ℝ) (f : (Q → ℝ) → ℝ) :
    probes V x f = ∑ i, x i * f (V i) := by
  simp only [probes,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,point]

theorem probes_mass (V : J → Q → ℝ) (x : J → ℝ) : mass (probes V x) = ∑ i, x i := by
  simp [mass,probes_apply]

@[simp] theorem probes_zero (V : J → Q → ℝ) : probes V 0 = 0 := by simp [probes]

theorem probes_add (V : J → Q → ℝ) (x y : J → ℝ) :
    probes V (x+y) = probes V x + probes V y := by
  simp only [probes,Pi.add_apply,add_smul,sum_add_distrib]

theorem probes_var {Z : Type} [TopologicalSpace Z] (V : J → Q → ℝ) {x : Z → J → ℝ}
    (hx : Continuous x) : Varies fun z => probes V (x z) := by
  intro A _ a f ha hf
  simp only [probes_apply]
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i |>.comp (hx.comp ha))).mul (hf.comp (continuous_id.prodMk continuous_const))

theorem probes_le {x : J → ℝ} (hx : x ∈ box J 0 M) (V : J → Q → ℝ) :
    mass (probes V x) ≤ Fintype.card J * M := by
  rw [probes_mass]
  exact (sum_le_sum (fun i _ => (hx i).2)).trans_eq (by simp)

theorem probes_shift {x : J → ℝ} (hx : x ∈ box J 0 M) (V : J → Q → ℝ) (j : J)
    (hs : s ∈ Set.Ioc (0:ℝ) (M-mass (probes V x))) :
    ∃ y ∈ box J 0 M, probes V y = probes V x + s • point (V j) := by
  classical
  let d := fun i => if i = j then s else 0
  refine ⟨x + d,fun i => ?_,?_⟩
  · have hl : x i ≤ mass (probes V x) :=
      (single_le_sum (f := x) (fun i _ => (hx i).1) (mem_univ i)).trans_eq (probes_mass _ _).symm
    rw [Pi.add_apply]
    have hn : d i ∈ Set.Icc (0:ℝ) s := by unfold d; split <;> simp [hs.1.le]
    exact ⟨add_nonneg (hx i).1 hn.1,by linarith [hn.2,hs.2]⟩
  rw [probes_add]
  congr 1
  funext f
  simp [probes_apply,d,ite_mul,Pi.smul_apply,point]
end

theorem Mesh.probes_marked (g : Mesh V a b ε) (H : Window W a b)
    {x : J → ℝ} (hx : x ∈ box J 0 M) : Marked (probes V x) a b :=
  marked_sum _ H.pos.le H.one fun i _ =>
    (Marked.single H.pos.le H.one (g.mem i)).scale (hx i).1

def excess (p : Dist Q) (n : ℕ) (W : (Fin k → Q) → ℝ) (K : Rate Q) (N : ℕ) (h ε : ℝ)
    (t : ℝ) (L : Rate Q) (μ : Trial Q) :=
  value p W t L μ - avgFree p n W t L K N h - penalty k ε * t - ε * mass L

abbrev Domain (Q J : Type) [Fintype Q] (T M : ℝ) :=
  Set.Icc (0:ℝ) T × (J → Set.Icc (0:ℝ) M) × Trial Q

namespace Domain
variable (z : Domain Q J T M)

def time := z.1.val
def coord := fun i => (z.2.1 i).val
def law := z.2.2

omit [Fintype J] in
theorem time_mem : time z ∈ Set.Icc (0:ℝ) T := z.1.property
omit [Fintype J] in
theorem coord_mem : coord z ∈ box J 0 M := fun i => (z.2.1 i).property

omit [Fintype J] in
theorem time_ct : Continuous (time (Q := Q) (J := J) (T := T) (M := M)) :=
  continuous_subtype_val.comp continuous_fst

omit [Fintype J] in
theorem coord_ct : Continuous (coord (Q := Q) (J := J) (T := T) (M := M)) :=
  continuous_pi fun i =>
    continuous_subtype_val.comp ((continuous_apply i).comp (continuous_fst.comp continuous_snd))

omit [Fintype J] in
theorem law_ct : Continuous (law (Q := Q) (J := J) (T := T) (M := M)) :=
  continuous_snd.comp continuous_snd

def pack {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) T) {x : J → ℝ}
    (hx : x ∈ box J 0 M) (μ : Trial Q) : Domain Q J T M :=
  (⟨t,ht⟩,(fun i => ⟨x i,hx i⟩),μ)

end Domain

end
end Selection

