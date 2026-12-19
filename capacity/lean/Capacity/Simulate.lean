module

public import Capacity.Independent
public import Capacity.Cones
public import Capacity.ScoreLaw

/-! Local distributional certificates. The test function may read the
true target as well as both likelihoods. -/
@[expose] public section
namespace Capacity
noncomputable section

structure Sim {G Ω U : Type} [Fintype G] [DecidableEq G] [Fintype Ω]
    (p : FD Ω) (s : Set G) (a : (G → Ω) → U) (law : (U → ℝ) → ℝ) : Prop where
  uses : Uses s a
  eq : ∀ f, (FD.bank G p).E (fun w ↦ f (a w)) = law f

namespace Sim
variable {G Ω U : Type} [Fintype G] [DecidableEq G] [Fintype Ω] {p : FD Ω}
  {s t : Set G} {a : (G → Ω) → U} {law : (U → ℝ) → ℝ}

theorem more (h : Sim p s a law) (ht : s ⊆ t) : Sim p t a law :=
  ⟨h.uses.more ht,h.eq⟩

theorem change_law {law' : (U → ℝ) → ℝ} (h : Sim p s a law) (he : ∀ f, law f = law' f) :
    Sim p s a law' := ⟨h.uses,fun f ↦ (h.eq f).trans (he f)⟩

theorem sample (p : FD Ω) (g : G) (w : Ω → U) (hs : g ∈ s)
    (he : ∀ f,p.E (fun v ↦ f (w v)) = law f) :
    Sim p s (fun x ↦ w (x g)) law :=
  ⟨fun _ _ h ↦ congrArg w (h g hs), fun f ↦
    (FD.pi_E_coord (fun _ : G ↦ p) g (fun v ↦ f (w v))).trans (he f)⟩

theorem separate (p : FD Ω) (g : G) (a : Ω → (G → Ω) → U) (q : Ω → (U → ℝ) → ℝ)
    (t : Ω → Set G) (hs : g ∈ s) (hm : ∀ v, t v ⊆ s) (hf : ∀ v, g ∉ t v)
    (h : ∀ v, Sim p (t v) (a v) (q v)) (hq : ∀ f,p.E (fun v ↦ q v f) = law f) :
    Sim p s (fun x ↦ a (x g) x) law := by
  constructor
  · intro x y he
    dsimp only
    rw [he g hs]
    exact ((h _).uses.more (hm _)) x y he
  intro f
  refine (FD.draw p g (fun v x ↦ f (a v x)) ?_).trans ?_
  · intro v
    exact ((h v).uses.comp f).more fun k hk e ↦ hf v (e.symm ▸ hk)
  exact (FD.agree _ fun v ↦ (h v).eq f).trans (hq f)

end Sim

namespace Cover
variable {C Ω U I : Type} {n : ℕ} (H : Cover C n)
  [Fintype Ω] (p : FD Ω) {r : ℕ} {g : H.G} {c : C}

theorem select (hr : r ≤ n) (d : Ω → C) (hcd : ∀ v, c ≠ d v)
    (a : Ω → (H.G → Ω) → U) (q : Ω → (U → ℝ) → ℝ)
    (h : ∀ v,Sim p (H.branch r (H.go c g) (d v)) (a v) (q v))
    {law : (U → ℝ) → ℝ} (hq : ∀ f,p.E (fun v ↦ q v f) = law f) :
    Sim p (H.branch (r+1) g c) (fun x ↦ a (x (H.go c g)) x) law :=
  Sim.separate p (H.go c g) a q _ (H.tip r g c)
    (fun v ↦ H.inside _ _ _ _ (hcd v)) (fun _ ↦ H.away hr _ _) h hq

def branches (r : ℕ) (g : H.G) (d : I → C) : Set H.G :=
  {z | ∃ i,z ∈ H.branch r g (d i)}

theorem branches_away (hr : r ≤ n) (d : I → C) : g ∉ H.branches r g d := by
  rintro ⟨i,hi⟩
  exact H.away hr _ _ hi

theorem branches_sub {d : I → C} (hcd : ∀ i,c ≠ d i) :
    H.branches r g d ⊆ H.sector r g c := by
  rintro _ ⟨i,hi⟩
  exact Or.inr ⟨d i,hcd i,hi⟩

omit [Fintype Ω] in
theorem branches_uses {d : I → C} {a : I → (H.G → Ω) → U}
    (hu : ∀ i,Uses (H.branch r g (d i)) (a i)) :
    Uses (H.branches r g d) (fun x i ↦ a i x) :=
  fun x y h ↦ funext fun i ↦ hu i x y (fun z hz ↦ h z ⟨i,hz⟩)

theorem branches_pairwise (hr : r ≤ n) {d : I → C} (hd : Function.Injective d) :
    Pairwise fun i j ↦ Disjoint (H.branch r g (d i)) (H.branch r g (d j)) :=
  fun _ _ he ↦ H.apart hr _ _ _ (hd.ne he)

variable [Fintype I] [DecidableEq I]

theorem check_sim (hr : r ≤ n) (d : I → C) (hd : Function.Injective d) (hcd : ∀ i,c ≠ d i)
    (x : I → BC) (a : I → (H.G → Ω) → Mark)
    (ha : ∀ i,Sim p (H.branch r g (d i)) (a i) (x i).marked) (b : B₂) :
    Sim p (H.sector r g c)
      (fun z ↦ BP.row (b+Ch.par (fun i ↦ (a i z).1)) fun i ↦ (a i z).2)
      ((Ch.check x).observe b) := by
  let merge (u : I → Mark) := BP.row (b+Ch.par (fun i ↦ (u i).1)) fun i ↦ (u i).2
  refine ⟨((H.branches_uses (fun i ↦ (ha i).uses)).comp merge).more (H.branches_sub hcd),?_⟩
  intro f
  let q (i : I) := fair.join (x i).law
  let obs (i : I) (y : B₂ × (x i).Y) : Mark := (y.1,(x i).score y.2)
  have he (i : I) (u : Mark → ℝ) :
      (FD.bank H.G p).E (fun z ↦ u (a i z)) = (q i).E (fun y ↦ u (obs i y)) :=
    ((ha i).eq u).trans (FD.join_E fair _ (fun y ↦ u (obs i y))).symm
  refine (FD.joint p _ (H.branches_pairwise hr hd) a (fun i ↦ (ha i).uses)
    q obs he (fun u ↦ f (merge u))).trans ?_
  rw [Ch.observe_row]
  let test (z : (I → B₂) × Ch.Data x) :=
    f (BP.row (b+Ch.par z.1) fun i ↦ (x i).score (z.2 i))
  have hs := congrArg (fun z ↦ z.E test)
    (FD.pi_join (fun _ : I ↦ fair) (fun i ↦ (x i).law))
  rw [FD.join_E,FD.map_E] at hs
  exact hs.symm

variable {A : Type} [Fintype A] [Nonempty A]

theorem site_sim (hr : r ≤ n) (d : I → C) (hd : Function.Injective d) (hcd : ∀ i,c ≠ d i)
    (L : Ch A) (t : A → B₂) (s : I → A → B₂) (x : I → BC)
    (u : FD A) (hu : u = FD.unif A) (ht : u.map t = fair)
    (w : Ω → A × L.Y)
    (hw : ∀ f : A × L.Y → ℝ,p.E (fun v ↦ f (w v)) = (u.join L.law).E f)
    (a : I → B₂ → (H.G → Ω) → Weight)
    (ha : ∀ i b,Sim p (H.branch r g (d i)) (a i b) ((x i).observe b)) :
    Sim p (H.sector r g c) (fun z ↦ (t (w (z g)).1,
      BP.site t s (fun v ↦ L.law v (w (z g)).2) fun i ↦ a i (s i (w (z g)).1) z))
      (Ch.focus u t (Ch.held L s x)).marked := by
  let merge (y : A × L.Y) (m : I → Weight) := (t y.1,BP.site t s (fun v ↦ L.law v y.2) m)
  let law (y : A × L.Y) (f : Mark → ℝ) :=
    (Ch.inputData x fun i ↦ s i y.1).E fun h ↦ f (merge y (fun i ↦ (x i).score (h i)))
  refine Sim.separate p g
    (fun v z ↦ merge (w v) (fun i ↦ a i (s i (w v).1) z))
    (fun v ↦ law (w v)) (fun _ ↦ H.branches r g d)
    (Or.inl rfl) (fun _ ↦ H.branches_sub hcd)
    (fun _ ↦ H.branches_away hr d) ?_ ?_
  · intro v
    refine ⟨(H.branches_uses (fun i ↦ (ha i _).uses)).comp (merge (w v)),?_⟩
    intro f
    exact FD.joint p _ (H.branches_pairwise hr hd) _ (fun i ↦ (ha i _).uses)
      (fun i ↦ (x i).law (s i (w v).1)) (fun i ↦ (x i).score)
      (fun i ↦ (ha i _).eq) (fun m ↦ f (merge (w v) m))
  intro f
  refine (hw (fun y ↦ law y f)).trans ?_
  rw [FD.join_E,Ch.marked_site x u L t s hu ht]

end Cover
end
end Capacity

