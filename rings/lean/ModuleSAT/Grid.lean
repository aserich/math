module
public import ModuleSAT.Histogram
public import ModuleSAT.Modulus

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Finite G] [Finite F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}

abbrev Counts (G : Type) [AddCommGroup G] [Finite G] (n : ℕ) :=
  Histogram (AddSubgroup G) n

def meshError (G F : Type) [AddCommGroup G] [Finite G] [Finite F] (k : ℕ) (t : ℝ) (n : ℕ) :=
  slopeCost G F k t * (2 * Fintype.card (AddSubgroup G) / n)

def mesh (w : Marks G F k) (t : ℝ) (n : ℕ) [NeZero n] (z : Counts G n) :=
  penalized w t (empiricalLaw z)

theorem mesh_exists (w : Marks G F k) (t : ℝ) (n : ℕ) [NeZero n] :
    ∃ z, IsMaxOn (mesh w t n) Set.univ z := by
  classical
  obtain ⟨z,_⟩ := histogram_exists (point (⊤ : AddSubgroup G)) n
  obtain ⟨x,_,hx⟩ := exists_max_image univ (mesh w t n) ⟨z,mem_univ _⟩
  exact ⟨x,fun _ _ => hx _ (mem_univ _)⟩

theorem mesh_cover (w : Marks G F k) (ht : 0 ≤ t) (n : ℕ) [NeZero n] :
    ∃ z, best w t 0 - mesh w t n z ≤ meshError G F k t n := by
  obtain ⟨μ,he⟩ := (penalty_exact w ht).1
  obtain ⟨z,hz⟩ := histogram_near μ n
  refine ⟨z,?_⟩
  rw [← he]
  exact (le_abs_self _).trans (penalty_close _ ht hz)

def gridValue (w : Marks G F k) (t : ℝ) (n : ℕ) [NeZero n] :=
  sSup (Set.range (mesh w t n))

theorem grid_enclosure (w : Marks G F k) (ht : 0 ≤ t) (n : ℕ) [NeZero n] :
    best w t 0 ∈ Set.Icc (gridValue w t n) (gridValue w t n + meshError G F k t n) := by
  obtain ⟨x,hx⟩ := mesh_exists w t n
  have he : gridValue w t n = mesh w t n x := IsGreatest.csSup_eq
    ⟨⟨x,rfl⟩,by rintro _ ⟨z,rfl⟩;exact hx (Set.mem_univ _)⟩
  obtain ⟨z,hz⟩ := mesh_cover w ht n
  rw [he]
  exact ⟨penalized_le _ ht _,by linarith [show mesh w t n z ≤ mesh w t n x from hx (Set.mem_univ _)]⟩

theorem grid_rounded (w : Marks G F k) (ht : 0 ≤ t) (n : ℕ) [NeZero n]
    {f : Counts G n → ℝ} {x : Counts G n}
    (hf : ∀ i, |f i - mesh w t n i| ≤ ε) (hx : ∀ i, f i ≤ f x) :
    best w t 0 ∈ Set.Icc (f x - ε) (f x + ε + meshError G F k t n) := by
  obtain ⟨z,hz⟩ := mesh_cover w ht n
  have he : mesh w t n x ≤ best w t 0 := penalized_le w ht _
  exact ⟨by linarith [(abs_le.mp (hf x)).2],by linarith [(abs_le.mp (hf z)).1,hx z]⟩

theorem grid_converges (w : Marks G F k) (ht : 0 ≤ t) :
    Tendsto (fun n => gridValue w t (n+1)) atTop (𝓝 (best w t 0)) := by
  have he : Tendsto (meshError G F k t) atTop (𝓝 0) := by
    unfold meshError
    simpa using (tendsto_const_nhds (x := 2 * (Fintype.card
      (AddSubgroup G):ℝ)) |>.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
      |>.const_mul (slopeCost G F k t))
  have hh : Tendsto (fun n => best w t 0 - meshError G F k t (n+1)) atTop (𝓝 (best w t 0)) := by
    simpa only [Function.comp_def,sub_zero] using
      (((show Tendsto _ _ _ from he).comp (tendsto_add_atTop_nat 1)).const_sub (best w t 0))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hh tendsto_const_nhds
    (fun n => sub_le_iff_le_add.mpr (grid_enclosure w ht (n+1)).2)
    (fun n => (grid_enclosure w ht (n+1)).1)

end
end ModuleSAT

