module
public import OddSpin.PrescribedHeat
public import OddSpin.MarkedHierarchy

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Pointwise representatives of the response on a finite mesh

An arbitrary mesh law can be approximated without changing any of its
cut times. On each cell of old trees the finite response is constant.
Hence its limit has an unambiguous value even at the boundary of a
cell, using the same right-continuous convention as the hierarchy. -/
open Moment OneStep Set
variable {n i : ℕ} {a c : ℝ} {ms : List ℝ} {T U : Shape} {x : Box forest}

lemma EqualAt.with_endpoints (h : EqualAt n ms T U) (ht : Good n T) (hu : Good n U) :
    EqualAt n (mesh ms) T U := by
  intro t he j hj l hl
  simp only [mesh,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at he
  rcases he with rfl|ha|rfl
  · exact iff_of_true (ht.nn _ _) (hu.nn _ _)
  · exact h t ha j hj l hl
  · by_cases eq : j=l
    · subst l; rw [ht.refl hj,hu.refl hj]
    exact iff_of_false (not_le_of_gt (ht.lt j hj l hl eq)) (not_le_of_gt (hu.lt j hj l hl eq))

lemma raw_subseq {u : ℕ → Box forest} (hu : ∀ j, Cube (u j)) (hx : Cube x)
    (h : Approaches u x) (i : ℕ) :
    ∃ φ : ℕ → ℕ, ∀ᵐ T ∂law (degree i),
      Tendsto (fun j => Tree.raw (u (φ j)) (degree i) T) atTop (𝓝 (Tree.raw x (degree i) T)) := by
  have hc : TendstoInMeasure (law (degree i)) (fun j => Tree.raw (u j) (degree i)) atTop
      (Tree.raw x (degree i)) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero ?_
    have he := ENNReal.tendsto_ofReal (h i)
    rw [ENNReal.ofReal_zero] at he
    apply he.congr
    intro j
    have hg := ((raw_test (hu j) (degree i)).int (law (degree i))).sub ((raw_test hx (degree i)).int _)
    rw [eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hg,raw_dist (hu j) hx]
    rfl
  obtain ⟨φ,_,hφ⟩ := hc.exists_seq_tendsto_ae
  exact ⟨φ,hφ⟩

lemma on_cell {F : Shape → ℝ} (ht : Good n T)
    (h : ∀ᵐ U ∂law n, EqualAt n ms U T → F U = F T) :
    retainedAvg n ms F T = F T := by
  have he : F =ᵐ[portion n ms T] fun _ => F T := by
    filter_upwards [ae_restrict_of_ae h,ae_restrict_mem (event_meas n ms T)]
      with U hu he using hu he
  have hh := chance_pos ht ms
  unfold retainedAvg
  rw [integral_congr_ae he]
  apply (div_eq_iff hh.ne').mpr
  rw [chance, integral_const,integral_const,smul_eq_mul,smul_eq_mul,mul_one,mul_comm]

lemma closure_reads {u : ℕ → Box forest} (hu : ∀ j, Cube (u j)) (hx : Cube x)
    (h : Approaches u x) (i : ℕ)
    (hr : ∀ j T U, Good (degree i) T → Good (degree i) U → EqualAt (degree i) (mesh ms) T U →
      Tree.raw (u j) (degree i) T = Tree.raw (u j) (degree i) U) :
    retainedAvg (degree i) ms (Tree.raw x (degree i)) =ᵐ[law (degree i)] Tree.raw x (degree i) := by
  obtain ⟨φ,hφ⟩ := raw_subseq hu hx h i
  filter_upwards [hφ,good_ae _] with T ht hg
  apply on_cell hg
  filter_upwards [hφ,good_ae _] with U hv hw
  intro he
  exact tendsto_nhds_unique (hv.congr fun j => hr (φ j) U T hw hg (he.with_endpoints hw hg)) ht

theorem finite_mesh_response (h : Ladder 0 (ms++[1])) (hc : 0 ≤ c) (ha : Tiny a)
    (x : Nested (mesh ms)) :
    ∃ y : Nested (mesh ms), Same (borelBox y) (R c a (borelBox x)) := by
  have ho := h.ordered le_rfl
  obtain ⟨z,hz⟩ := atomic_seq x
  let u (j : ℕ) : Record := ⟨ms,ho,z j⟩
  have hg := solution_graph hc ha (borel_mem ho x)
  obtain ⟨y,hy⟩ := projection_from_closure hg.new h
  refine ⟨y,raw_same (borel_cube _) hg.new.1 ?_⟩
  intro i
  have hr := closure_reads (ms:=ms) (u:=fun j => (u j).out c ha)
    (fun j => ((u j).out_mem c ha).1) hg.new.1 (hg.out_limit (u:=u) hc (borel_app hz)) i
    (fun j _ _ ht hv he => reply_agrees ha c (z j) ht hv he)
  filter_upwards [hr,good_ae _] with T ht hv
  rw [borel_raw _ hv.1,(hy i).1 T hv,ht]



lemma borel_breakdown (ho : ordered ms) (x : Nested (mesh ms)) :
    ∃ s : Rises (0::ms), s.total ≤ 1 ∧
      ∀ t ∈ Ico (0:ℝ) 1, pair (borelBox x) t = s.up t := by
  have hF := borel_profile ho x
  have he : ByCuts (pair (borelBox x)) 0 (0::ms) := by
    intro r hr t ht he
    apply borel_reads x 2
    intro j hj i hi l hl
    have hh : (j≤r ↔ j≤t) := by
      rcases List.mem_append.mp (show j ∈ (0::ms)++[1] from hj) with h|h
      · exact he j h
      simp only [List.mem_singleton] at h
      rw [h];exact iff_of_false (not_le.mpr hr.2) (not_le.mpr ht.2)
    by_cases h : i=l <;> simp [duo,h,hi,hl,hh]
  have hp (t) (ht : t ∈ Ico (0:ℝ) 1) (h : ∀ r ∈ 0::ms,t<r) : pair (borelBox x) t=0 :=
    False.elim (ht.1.not_gt (h 0 List.mem_cons_self))
  simpa using breakdown hF (ms:=0::ms) (levels_of_ordered ho) le_rfl he
    ⟨0,left_mem_Icc.mpr zero_le_one⟩ (hF.range _).1 hp

/-- Lemma 10.1 for a finite list of levels, including arbitrary
Borel branching. The same response represents all even orders at once. -/
theorem finite_comparison (h : Ladder 0 (ms++[1])) (hc : 0 < c) (ha : Tiny a)
    (x : Nested (mesh ms)) :
    ∃ (s : Rises (0::ms)) (y : Nested (mesh ms)), s.total ≤ 1 ∧
      (∀ t ∈ Ico (0:ℝ) 1, pair (borelBox x) t = s.up t) ∧
      Same (borelBox y) (R c a (borelBox x)) ∧
      |remSite c (S c a) (borelBox x)| ≤ max (3*c/2) (errCoeff c)*a^2 ∧
      ∀ i T, Good (degree i) T →
        |borelMoment y (degree i) T - s.spin c (degree i) T| ≤
          c * (2^degree i*8192*a^2) := by
  have ho := h.ordered le_rfl
  have hx := borel_mem ho x
  obtain ⟨s,hs,he⟩ := borel_breakdown ho x
  obtain ⟨y,hy⟩ := finite_mesh_response h hc.le ha x
  refine ⟨s,y,hs,he,hy,(completed_cost hc ha (le_max_left _ _) (le_max_right _ _)).value _ hx,?_⟩
  intro i T ht
  have hh : ∀ᵐ t ∂Replica.unit, |pair (borelBox x) t-s.up t| ≤ 0 := by
    filter_upwards [inside_unit] with t hu; rw [he _ hu];simp
  obtain ⟨U,hu,hv,hy',hm⟩ := ht.find_tape (mesh ms)
    ((good_ae _).and ((same_raw hy i).and (s.near ho hs hc ha hx le_rfl hh i)))
  rw [←hy',borel_raw _ hv.1,borel_reads y _ U T hu,s.agrees ho hs hc hv ht hu] at hm
  simpa only [allowance,zero_pow (by decide : 2≠0),mul_zero,add_zero] using hm

end
end OddSpin.Layer
