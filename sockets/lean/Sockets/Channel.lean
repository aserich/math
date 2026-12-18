module
public import Selection.Convergence

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S : Type} {L K M N : Rate S} {a b d : ℝ} {u v : S → ℝ}

abbrev Dist (X : Type) [Fintype X] := Selection.Dist X

/-- The reference law of a single observed experiment. The likelihood
    vector has coordinate means one, even for zero channel entries. -/
structure Chan (L : Rate S) (b : ℝ) : Prop extends Valid L b where
  unit : mass L = 1
  coord : ∀ i, L (fun v => v i) = 1

def skipObs : Rate S := point 1

def together (L K : Rate S) : Rate S :=
  fun f => L fun v => K fun w => f (v*w)

scoped infixr:70 " ⋆ₛ " => Sockets.together

theorem skip_chan (hb : 1 ≤ b) : Chan (skipObs (S := S)) b :=
  ⟨Valid.point hb (fun _ => ⟨zero_le_one,hb⟩),rfl,fun _ => rfl⟩

theorem Chan.of_draw {Y : Type} [Fintype Y] (ρ : Dist Y) {W : Y → S → ℝ}
    (hb : 1 ≤ b) (hw : ∀ y, W y ∈ box S 0 b) (h : ∀ i, ρ.E (fun y => W y i) = 1) :
    Chan (draw ρ W) b :=
  ⟨draw_valid _ hb hw,(draw_mean ρ W).unit,h⟩

theorem Chan.toMean (r : Chan L b) : Mean L :=
  ⟨r.toRegular,Supports.mono r.supp (Set.subset_univ _),r.unit⟩

theorem Chan.mean_const (r : Chan L b) (c : ℝ) : L (fun _ => c) = c :=
  r.toMean.const c

theorem Chan.grow (r : Chan L b) (h : b ≤ a) : Chan L a := ⟨r.widen h,r.unit,r.coord⟩

theorem Chan.lift_map {X : Type} (r : Chan L b) (g : X → S) :
    Chan (pull L g) b :=
  ⟨r.pull g,r.unit,fun j => r.coord (g j)⟩

@[simp] theorem together_skip (L : Rate S) : L ⋆ₛ skipObs = L := by
  ext f
  simp [together,skipObs,point]

@[simp] theorem skip_together (L : Rate S) : skipObs ⋆ₛ L = L := by
  ext f
  simp [together,skipObs,point]

theorem together_assoc (L K M : Rate S) :
    (L ⋆ₛ K) ⋆ₛ M = L ⋆ₛ K ⋆ₛ M := by
  ext f
  simp only [together,mul_assoc]

theorem together_eq (L K : Rate S) :
    L ⋆ₛ K = push (pair L K) (fun u => u.1*u.2) := rfl

theorem Chan.both (r : Chan L a) (s : Chan K b) : Chan (L ⋆ₛ K) (a*b) := by
  have hc : Continuous (fun x : (S → ℝ) × (S → ℝ) => x.1*x.2) :=
    continuous_fst.mul continuous_snd
  refine ⟨⟨(r.toRegular.pair s.toRegular).push_map hc,one_le_mul_of_one_le_of_one_le r.ge s.ge,
    Supports.push_map (Supports.pair r.supp s.supp s.toRules) hc ?_⟩,?_,?_⟩
  · intro x hx i
    exact ⟨mul_nonneg (hx.1 i).1 (hx.2 i).1,mul_le_mul (hx.1 i).2 (hx.2 i).2
      (hx.2 i).1 r.nn⟩
  · rw [together_eq,mass_push,mass_pair r.toRules,r.unit,s.unit,mul_one]
  intro i
  simp only [together,Pi.mul_apply,s.left _ (continuous_apply i),s.coord,mul_one,r.coord]

theorem both_var {Z : Type} [TopologicalSpace Z] {G H : Z → Rate S}
    (r : Varies G) (s : Varies H) :
    Varies fun z => G z ⋆ₛ H z :=
  Varies.push_map (G := fun z => pair (G z) (H z)) (v := fun _ u => u.1*u.2)
    (Varies.pair @r @s) ((continuous_fst.comp continuous_snd).mul
      (continuous_snd.comp continuous_snd))

theorem Chan.flip (r : Chan L a) (s : Chan K b) : Same (L ⋆ₛ K) (K ⋆ₛ L) := by
  constructor
  intro f hf
  unfold together
  rw [r.toRegular.flip s.toRegular (f := fun u v => f (u*v))
    (hf.comp (continuous_fst.mul continuous_snd))]
  exact congrArg K (funext fun v => congrArg L (funext fun u => congrArg f (mul_comm u v)))

theorem Chan.mix {x y : ℝ} (r : Chan L b) (s : Chan K b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x+y=1) :
    Chan (x • L + y • K) b := by
  refine ⟨(r.scale hx).plus (s.scale hy),?_,?_⟩
  · simp only [mass_add,mass_smul,r.unit,s.unit,mul_one,h]
  intro i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,r.coord,s.coord,mul_one,h]
end
end Sockets

