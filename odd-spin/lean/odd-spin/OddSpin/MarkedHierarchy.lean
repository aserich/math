module
public import OddSpin.BorelSeeds

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Literal
noncomputable section
open OddSpin.Tree OddSpin.OneStep OddSpin.Layer Set


/-! # Passing in both directions between a Borel spin tower and uniforms
A representation records one independent uniform for each transition.
At a leaf the expected sign is used, with no extra thermal randomness.
-/

abbrev Seeds := ℕ → U
abbrev Spins (rs : List ℝ) := Nested (rs ++ [1])

def Represents : (rs : List ℝ) → (Seeds → ℝ) → Spins rs → Prop
  | [], f, x => f 0 = polar x
  | _::rs, f, x =>
    ∃ r : U → Spins rs, Measurable r ∧ Measure.map r volume = (unroll x).toMeasure ∧
      ∀ u, Represents rs (fun z => f (join u z)) (r u)

variable {A : Type} [MeasurableSpace A] {ms : List ℝ}

lemma pushSeed (m : ℝ) {g : A → U → Nested ms} (hg : Measurable (Function.uncurry g)) :
    ∃ t : A → Nested (m::ms), Measurable t ∧
      ∀ i, Measure.map (g i) volume = (unroll (t i)).toMeasure := by
  let t : A → Nested (m::ms) := fun i => randomLaw g hg i
  have := compact_standard (Nested (m::ms))
  exact ⟨t,detect_law unroll (fun _ _ h => h) meas_unroll (kernel_meas g hg),fun _ => rfl⟩

theorem encode (rs : List ℝ) (f : A → Seeds → ℝ) (hf : Measurable (Function.uncurry f))
    (hb : ∀ i s, |f i s| ≤ 1) :
    ∃ t : A → Spins rs, Measurable t ∧ ∀ i, Represents rs (f i) (t i) := by
  induction rs generalizing A with
  | nil =>
    let g : A → Val := fun i => ⟨f i 0,abs_le.mp (hb i 0)⟩
    have hg : Measurable g := (hf.comp (measurable_id.prodMk measurable_const)).subtype_mk
    exact ⟨fun i => encodeBit (g i),encode_cont.measurable.comp hg,fun i =>
      (polar_encode (g i)).symm⟩
  | cons m rs ih =>
    let F (i : A × U) (s : Seeds) := f i.1 (join i.2 s)
    have hF : Measurable (Function.uncurry F) :=
      hf.comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_join (measurable_snd.comp measurable_fst) measurable_snd))
    obtain ⟨g,hg,he⟩ := ih F hF (fun _ _ => hb _ _)
    obtain ⟨t,ht,ht'⟩ := pushSeed (ms:=rs++[1]) m (g:=Function.curry g) hg
    refine ⟨t,ht,fun i => ?_⟩
    rw [Represents]
    exact ⟨Function.curry g i,hg.comp measurable_prodMk_left,ht' i,fun u => he (i,u)⟩

theorem decode (rs : List ℝ) :
    ∃ g : Spins rs → Seeds → ℝ, Measurable (Function.uncurry g) ∧
      (∀ x u, |g x u| ≤ 1) ∧ ∀ x, Represents rs (g x) x := by
  induction rs with
  | nil =>
    exact ⟨fun x _ => polar x,polar_cont.measurable.comp measurable_fst,
      fun x _ => polar_bound x,fun _ => rfl⟩
  | cons m rs ih =>
    obtain ⟨g,hg,hb,he⟩ := ih
    obtain ⟨r,hr,hr'⟩ := hasSampler m (rs++[1])
    let F (x : Spins (m::rs)) (s : Seeds) := g (r x (s 0)) (fun n => s (n+1))
    have hF : Measurable (Function.uncurry F) := by
      refine hg.comp (f:=fun i : Spins (m::rs) × Seeds => (r i.1 (i.2 0),fun n => i.2 (n+1))) ?_
      exact (hr.comp (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd))).prodMk
        (measurable_pi_iff.mpr fun n => (measurable_pi_apply (n+1)).comp measurable_snd)
    refine ⟨F,hF,fun _ _ => hb _ _,fun x => ?_⟩
    rw [Represents]
    exact ⟨r x,hr.comp measurable_prodMk_left,hr' x,fun u => he (r x u)⟩

theorem Trial.represents (X : Trial) : ∃ t : Nested (mesh X.levels),
    Represents (0 :: X.levels) X.spin t := by
  obtain ⟨t,_,h⟩ := encode (0 :: X.levels) (fun _ : Unit => X.spin)
    (X.measurable.comp measurable_snd) (fun _ => X.bound)
  exact ⟨t (),h ()⟩



lemma ordered_iff_ladder {u : ℝ} :
    (u :: (ms ++ [1])).Pairwise (· < ·) ↔ Ladder u (ms ++ [1]) := by
  induction ms generalizing u with
  | nil => simp [Ladder]
  | cons m ms ih =>
    rw [List.cons_append,List.pairwise_cons,ih,Ladder]
    exact ⟨fun h => ⟨h.1 m (List.mem_cons_self ..),h.2⟩,fun h => ⟨fun t ht =>
      (show Ladder u (m::ms++[1]) from ⟨h.1,h.2⟩).first ht,h.2⟩⟩

lemma Trial.ladder (X : Trial) : Ladder 0 (X.levels++[1]) :=
  ordered_iff_ladder.mp X.ordered

theorem uniform_realization (x : Nested (mesh ms)) :
    ∃ (g : Seeds → ℝ), Measurable g ∧ (∀ z, |g z| ≤ 1) ∧ Represents (0::ms) g x := by
  obtain ⟨f,hf,ha,hx⟩ := decode (0::ms)
  exact ⟨f x,hf.comp measurable_prodMk_left,ha x,hx x⟩

/-- The moment array is indexed by the very same seeds as the
finite-mesh pressure trial. -/
def RepresentsBox (X : Trial) (x : Moment.Box forest) :=
  ∃ y : Nested (mesh X.levels), Represents (0::X.levels) X.spin y ∧ borelBox y = x

theorem represents_box (X : Trial) : ∃ x ∈ domain, RepresentsBox X x := by
  obtain ⟨t,ht⟩ := X.represents
  exact ⟨_,borel_mem (X.ladder.ordered le_rfl) t,t,ht,rfl⟩

theorem uniform_box (h : Ladder 0 (ms++[1])) (x : Nested (mesh ms)) :
    ∃ X : Trial, X.levels = ms ∧ RepresentsBox X (borelBox x) := by
  obtain ⟨f,hf,ha,hx⟩ := uniform_realization x
  exact ⟨⟨ms,ordered_iff_ladder.mpr h,f,hf,ha⟩,rfl,x,hx,rfl⟩

/-- The domain in the fixed-point equation is precisely the L² closure
of the hierarchy of uniform-seed trials at all strict meshes. -/
theorem closure_iff {x : Moment.Box forest} (hx : Moment.Cube x)
    (hp : Heat.CDF (Moment.pair x)) :
    x ∈ domain ↔ ∃ (X : ℕ → Trial) (z : ℕ → Moment.Box forest),
      (∀ j, RepresentsBox (X j) (z j)) ∧ InMeanSquare z x := by
  rw [Link.domain_iff_mesh_closure hx hp]
  constructor
  · rintro ⟨rs,hr,u,hu⟩
    choose X _ hX using fun j => uniform_box (hr j) (u j)
    exact ⟨X,_,hX,hu⟩
  rintro ⟨X,z,hz,h⟩
  choose v _ h' using hz
  exact ⟨_,fun j => (X j).ladder,v,(funext h').symm ▸ h⟩


/-- Deleting mesh levels still gives one measurable mark for all
even orders. Orthogonality is with respect to the original tree law. -/
theorem projection_onto_mesh {x : Moment.Box forest} (hx : x ∈ domain)
    (hm : Ladder 0 (ms ++ [1])) :
    ∃ (g : Seeds → ℝ) (y : Nested (mesh ms)),
      Measurable g ∧ (∀ z, |g z| ≤ 1) ∧ Represents (0::ms) g y ∧
        ProjectsOn (Tree.raw x) ms y := by
  obtain ⟨y,hy⟩ := projection_from_closure hx hm
  obtain ⟨g,hg,hb,hr⟩ := uniform_realization y
  exact ⟨g,y,hg,hb,hr,hy⟩

end
end OddSpin.Literal
