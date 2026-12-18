module
public import Cycles.Quantize
public import Cycles.SpinLimit

@[expose] public section
namespace Cycles.System
noncomputable section
open Finset Real Filter Topology Smooth
open scoped Classical

variable {b r d : ℕ} {Gs : ℕ → System b} {D ε δ : ℝ} {g : GridBox}

def Root.round (x : Root b) (g : GridBox) : Root b := ⟨x.graph.round g,x.root⟩

theorem round_match {x y : Root b} (h : NearMarks r δ x y)
    (hd : x.graph.Admissible g.d g.D) (hn : ¬ boundary g.S r δ x) :
    (balls b).kind r (x.round g) = (balls b).kind r (y.round g) := by
  obtain ⟨R,h,hc⟩ := h
  have he {a c} (ha : R (x.graph.bare.fac a) (y.graph.bare.fac c)) :
      g.rep (x.graph.mark a) = g.rep (y.graph.mark c) := by
    refine GridBox.rep_eq (hd.good a) ⟨(hc ha).1,?_⟩
    intro u t ht
    have hh : ¬ |(x.graph.mark a).eval u - t| ≤ δ := by
      intro hh
      exact hn ⟨t,ht,_,mem_entries.mpr ⟨a,by rw [← bare_factors]; exact h.facts.src ha,_,rfl⟩,hh⟩
    rw [abs_le] at hh
    have ha' := abs_le.mp ((hc ha).2 u)
    constructor <;> intro ht' <;> by_contra hnot <;> apply hh <;> constructor <;> linarith
  apply Quotient.sound
  change same r (x.round g) (y.round g)
  unfold same Root.round
  dsimp only
  refine ⟨R,?_,?_,?_⟩
  · rw [round_adj,round_adj]; exact h.base
  · intro i j hij
    have hk := h.kind hij
    cases i <;> cases j
    · rfl
    · contradiction
    · contradiction
    exact congrArg some (he hij)
  intro i j i' j' hi hj p
  rw [round_arc,round_arc]
  exact h.ports hi hj p

theorem round_locally (h : Marked Gs) (hd : ∀ j, (Gs j).Admissible g.d g.D)
    (hs : ∀ t ∈ g.S, t ∉ Exceptional Gs) :
    ∃ μ, Locally (fun j => (Gs j).round g) μ := by
  let F (r : ℕ) (t : (balls b).Kind r) (x : Root b) := (balls b).kind r (x.round g) = t
  have H (r : ℕ) (t : (balls b).Kind r) :
      ∃ a, Tendsto (fun j => (Gs j).chance (F r t)) atTop (𝓝 a) := by
    apply cauchySeq_tendsto_of_complete
    rw [Metric.cauchySeq_iff]
    intro ε he
    have he' : 0 < ε/3 := by linarith
    obtain ⟨δ,hδ,hb⟩ := thresholds g.S hs r he'
    obtain ⟨M,hm⟩ := eventually_atTop.mp hb
    obtain ⟨N,hn⟩ := h.compare r (F r t) hδ he'
    have ha (j : ℕ) (hj : max M N ≤ j) (k : ℕ) (hk : max M N ≤ k) :
        (Gs j).chance (F r t) - (Gs k).chance (F r t) < ε := by
      have hc : (Gs k).chance (halo r δ (F r t)) ≤
          (Gs k).chance (F r t) + (Gs k).chance (boundary g.S r δ) := by
        apply chance_union
        rintro i ⟨y,hy,hn'⟩
        exact or_iff_not_imp_right.mpr fun e => (round_match hn' (hd k) e).trans hy
      linarith only [hc,he,hn j (le_of_max_le_right hj) k (le_of_max_le_right hk),
        hm k (le_of_max_le_left hk)]
    refine ⟨max M N,fun j hj k hk => ?_⟩
    rw [Real.dist_eq,abs_sub_lt_iff]
    exact ⟨ha j hj k hk,ha k hk j hj⟩
  choose μ hμ using H
  refine ⟨μ,fun r t => (hμ r t).congr' <| Eventually.of_forall fun j => ?_⟩
  unfold chance Balls.freq RootSample.avg
  apply Dist.eq
  intro i
  unfold bit
  by_cases e : (balls b).kind r ⟨(Gs j).round g,i⟩ = t
  · exact (ite_eq_left (show F r t ((Gs j).sample.atRoot i) from e)).trans
      (ite_eq_left (show (balls b).kind r (((Gs j).round g).sample.atRoot i) = t from e)).symm
  exact (ite_eq_right (show ¬ F r t ((Gs j).sample.atRoot i) from e)).trans
      (ite_eq_right (show ¬ (balls b).kind r (((Gs j).round g).sample.atRoot i) = t from e)).symm

/-- Admissible finite approximations to a continuously marked local limit. -/
structure Discretization (Gs : ℕ → System b) (d : ℕ) (D : ℝ) (S : ℕ → Finset ℝ)
    (μ : ℕ → Law b) : Prop where
  mesh : ∀ k, Mesh (S k) D (1/((k:ℝ)+1))
  tables : ∀ k, FiniteTables (fun j => (Gs j).round ⟨S k,d,D⟩)
  localLimit : ∀ k, Locally (fun j => (Gs j).round ⟨S k,d,D⟩) (μ k)

theorem discretize (h : Marked Gs) (hd : ∀ j, (Gs j).Admissible d D) :
    ∃ S μ, Discretization Gs d D S μ := by
  have H (k : ℕ) := mesh_exists h hd (show 0 < 1/((k:ℝ)+1) by positivity)
  choose S hm hs using H
  choose μ hμ using fun k => round_locally (g := ⟨S k,d,D⟩) h hd (hs k)
  exact ⟨S,μ,hm,fun _ => round_tables hd,hμ⟩

theorem quantized_formula (hd : ∀ j, (Gs j).Admissible d D)
    {S : ℕ → Finset ℝ} {μ : ℕ → Law b} (ht : Discretization Gs d D S μ) :
    Tendsto (fun k => pressure (μ k)) atTop (𝓝 (limUnder atTop (fun k => pressure (μ k)))) ∧
    Tendsto (fun j => (Gs j).P) atTop (𝓝 (limUnder atTop (fun k => pressure (μ k)))) := by
  have ht' : Tracks (fun j (_ : Unit) => (Gs j).P) (fun k _ => pressure (μ k)) := by
    intro ε he
    have hh : Tendsto (fun k : ℕ => (d:ℝ) * (1/((k:ℝ)+1))) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := (d:ℝ))).mul
        tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [hh.eventually (gt_mem_nhds (half_pos he))] with k hk
    let g : GridBox := ⟨S k,d,D⟩
    have hf := formula (Gs := fun j => (Gs j).round g) (d := d) (D := D)
      (fun j => Admissible.round (g := g) (hd j)) (ht.tables k) (ht.localLimit k)
    filter_upwards [Metric.tendsto_nhds.mp hf _ (half_pos he)] with j hj _
    rw [Real.dist_eq] at hj
    have hu := round_stability (g := g) (hd j) (ht.mesh k) (by positivity)
    exact (abs_sub_le _ ((Gs j).round g).P _).trans_lt
      ((add_lt_add (hu.trans_lt hk) hj).trans_eq (add_halves _))
  exact ⟨ht'.tends (),ht'.limit ()⟩

/-- Ordered-spin pressure converges for continuously marked local limits.
The outer limit is the limit of the finite-table order-rule formulas. -/
theorem continuous_formula (h : Marked Gs) (hd : ∀ j, (Gs j).Admissible d D) :
    ∃ S μ p, Discretization Gs d D S μ ∧ Tendsto (fun k => pressure (μ k)) atTop (𝓝 p) ∧
      Tendsto (fun j => (Gs j).P) atTop (𝓝 p) := by
  obtain ⟨S,μ,ht⟩ := discretize h hd
  exact ⟨S,μ,_,ht,quantized_formula hd ht⟩

end
end Cycles.System
