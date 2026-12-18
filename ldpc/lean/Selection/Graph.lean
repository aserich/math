module
public import Selection.Discrete

@[expose] public section
namespace Selection
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S I : Type} [Fintype I]

def draw (p : Dist I) (y : I → S) : Eval S := fun f => p.E fun i => f (y i)

theorem draw_eq (p : Dist I) (y : I → S) : draw p y = ∑ i, p i • point (y i) := by
  ext f
  simp only [draw,Dist.E,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,point]

theorem draw_mean [TopologicalSpace S] (p : Dist I) (y : I → S) : Mean (draw p y) := by
  refine ⟨?_,?_,p.const _⟩
  · rw [draw_eq]
    exact reg_sum univ fun i _ => (point_reg _).scale _
  exact fun {_} _ h => p.nonneg fun _ => h _ trivial

theorem draw_support [TopologicalSpace S] (p : Dist I) {y : I → S} {T : Set S}
    (hy : ∀ i, y i ∈ T) : Supports (draw p y) T :=
  fun {_} _ h => p.nonneg fun i => h _ (hy i)

theorem draw_valid (p : Dist I) {b : ℝ} (hb : 1 ≤ b) {y : I → S → ℝ}
    (hy : ∀ i, y i ∈ box S 0 b) : Valid (draw p y) b :=
  ⟨(draw_mean _ _).toRegular,hb,draw_support p hy⟩

theorem draw_var [TopologicalSpace S] {Z : Type} [TopologicalSpace Z]
    {p : Z → Dist I} {y : Z → I → S} (hp : Continuous p) (hy : ∀ i, Continuous fun z => y z i) :
    Varies fun z => draw (p z) (y z) := by
  intro A _ a f ha hf
  exact Dist.continuous_E (hp.comp ha) fun i =>
    hf.comp (continuous_id.prodMk ((hy i).comp ha))

variable {Q V : Type} [Fintype V] {k : ℕ} {W : (Fin k → Q) → ℝ} {a b t : ℝ}

def tupleTest (W : (Fin k → Q) → ℝ) (i : Fin k → V) (z : V → Q) := W (z ∘ i)

def graphUnit [Nonempty V] (W : (Fin k → Q) → ℝ) : Rate (V → Q) :=
  draw (Dist.uniform (Fin k → V)) (tupleTest W)

theorem graphUnit_valid [Nonempty V] (hb : 1 ≤ b)
    (h : ∀ z, W z ∈ Set.Icc 0 b) : Valid (graphUnit (V := V) W) b :=
  draw_valid _ hb fun _ _ => h _

theorem graph_eq [Nonempty V] (W : (Fin k → Q) → ℝ) (t : ℝ) :
    graphRate (V := V) W t = ((Fintype.card V : ℝ) * t) • graphUnit W := by
  ext f
  rw [Pi.smul_apply,smul_eq_mul,graphUnit,draw,Dist.uniform_E]
  simp only [graphRate,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  rw [← mul_div_assoc,div_mul_eq_mul_div]
  rfl

theorem graph_valid [Nonempty V] (hb : 1 ≤ b)
    (h : ∀ z, W z ∈ Set.Icc 0 b) (ht : 0 ≤ t) : Valid (graphRate (V := V) W t) b := by
  rw [graph_eq]
  exact (graphUnit_valid hb h).scale (by positivity)

theorem graph_mass [Nonempty V] (W : (Fin k → Q) → ℝ) (t : ℝ) :
    mass (graphRate (V := V) W t) = Fintype.card V * t := by
  rw [graph_eq,mass_smul,graphUnit,(draw_mean _ _).unit,mul_one]

theorem graph_blur (W : (Fin k → Q) → ℝ) (t s : ℝ) :
    graphRate (V := V) (blur s W) t = push (graphRate W t) (blur s) := rfl

theorem graph_add (W : (Fin k → Q) → ℝ) (s t : ℝ) :
    graphRate (V := V) W (t+s) = graphRate W t + graphRate W s := by
  ext f
  simp only [graphRate, Pi.add_apply]
  ring

@[simp] theorem graph_zero (W : (Fin k → Q) → ℝ) :
    graphRate (V := V) W 0 = 0 := by ext f; simp [graphRate]

variable [Fintype Q]

theorem density_blur (p : Dist Q) (hb : 1 ≤ b) (h : ∀ z, W z ∈ Set.Icc 0 b)
    (ht : 0 ≤ t) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) {ε : ℝ}
    (he : ∀ x ∈ Set.Icc 0 b, |phi (soft s x) - phi x| ≤ ε) {n : ℕ} (hn : 0 < n) :
    |density p (blur s W) t n - density p W t n| ≤ ε * t := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hn' : 0 < (n : ℝ) := by positivity
  have hc := (graph_valid (V := Fin n) hb h ht).blur_cost hs (independent p) he
  rw [graph_mass,Fintype.card_fin,← graph_blur] at hc
  rw [density,density,← sub_div,abs_div,abs_of_pos hn',div_le_iff₀ hn']
  exact hc.trans_eq (by ring)

end
end Selection

