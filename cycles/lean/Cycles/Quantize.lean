module
public import Cycles.Rounding
public import Cycles.BadLevels
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section
namespace Cycles.System
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

variable {b d : ℕ} {Gs : ℕ → System b} {D ε : ℝ}

theorem mesh_exists (h : Marked Gs) (hd : ∀ j, (Gs j).Admissible d D) (he : 0 < ε) :
    ∃ S : Finset ℝ, Mesh S D ε ∧ ∀ t ∈ S, t ∉ Exceptional Gs := by
  let I := ↥(Exceptional Gs)ᶜ
  let U (t : I) := Set.Ioo t.val (t.val+ε)
  have hs : Set.Icc (-D) D ⊆ ⋃ t, U t := by
    intro x _
    have hn : ¬ Set.Ioo (x-ε) x ⊆ Exceptional Gs := by
      intro hi
      have hm := ((countable h hd).mono hi).measure_zero (μ := volume)
      rw [Real.volume_Ioo,ENNReal.ofReal_eq_zero] at hm
      linarith
    obtain ⟨t,⟨ht,ht'⟩,ht''⟩ := Set.not_subset.mp hn
    exact Set.mem_iUnion.mpr ⟨⟨t,ht''⟩,ht',by linarith⟩
  obtain ⟨T,hT⟩ := isCompact_Icc.elim_finite_subcover U (fun _ => isOpen_Ioo) hs
  refine ⟨T.image Subtype.val,?_,?_⟩
  · intro x hx
    obtain ⟨t,ht,ht'⟩ := Set.mem_iUnion₂.mp (hT (abs_le.mp hx))
    exact ⟨t.val,mem_image_of_mem _ ht,sub_lt_iff_lt_add.mpr ht'.2,ht'.1⟩
  intro y hy
  obtain ⟨t,_,rfl⟩ := mem_image.mp hy
  exact t.property

variable (G : System b) (g : GridBox)

abbrev round : System b where
  V := G.V
  A := G.A
  mark a := g.rep (G.mark a)
  slot a k := G.slot a (Fin.cast (g.arity _) k)

theorem round_port : (G.round g).net.atPort = G.bare.atPort := by
  funext a p i
  apply propext
  constructor
  · rintro ⟨h,he⟩
    exact ⟨h.trans_eq (g.arity _),he⟩
  rintro ⟨h,he⟩
  exact ⟨h.trans_eq (g.arity _).symm,he⟩

theorem round_arc : (G.round g).net.arc = G.bare.arc := by
  funext x p y
  cases x <;> cases y <;> try rfl
  exact congrFun (congrFun (congrFun (G.round_port g) _) p) _

theorem round_adj : (G.round g).net.adj = G.bare.adj := by
  funext x y; simp only [Network.adj,round_arc]

theorem round_inc (i : G.V) : (G.round g).net.incident i = G.net.incident i := by
  unfold Network.incident; rw [round_port]

theorem round_read (y : G.V → Spin b) (a : G.A) :
    (G.round g).read y a = G.read y a := by
  funext p
  unfold read
  by_cases h : p < (G.mark a).arity
  · rw [dite_eq_left h,dite_eq_left (h.trans_eq (g.arity _).symm)]; rfl
  rw [dite_eq_right h,dite_eq_right (fun e => h (e.trans_eq (g.arity _)))]

variable {g G}

theorem Admissible.good (h : G.Admissible g.d g.D) (a : G.A) : g.Good (G.mark a) :=
  ⟨h.arity a,h.bound a,h.super a⟩

theorem Admissible.round (h : G.Admissible g.d g.D) : (G.round g).Admissible g.d g.D :=
  ⟨fun i => by rw [round_inc]; exact h.degree i,
    fun a => (GridBox.rep_cell (h.good (g := g) a)).1.1,
    fun a => (GridBox.rep_cell (h.good (g := g) a)).1.2.1,
    fun a => (GridBox.rep_cell (h.good (g := g) a)).1.2.2⟩

theorem round_tables (hd : ∀ j, (Gs j).Admissible g.d g.D) :
    FiniteTables (fun j => (Gs j).round g) :=
  ⟨(g.finite_reps b).toFinset, fun j a => (g.finite_reps b).mem_toFinset.mpr
    ⟨_,(hd j).good (g := g) a,rfl⟩⟩

theorem partition_stability {X : Type} [Nonempty X] [Fintype X] {H K : X → ℝ}
    (h : ∀ x, |H x - K x| ≤ ε) : |log (partition H) - log (partition K)| ≤ ε := by
  have hb (p : Dist X) := p.abs_bound h
  simp only [Dist.sub,abs_le] at hb
  have hu := variational K (gibbs H)
  have hv := variational H (gibbs K)
  rw [abs_le]
  constructor <;> linarith only [hb (gibbs H),hb (gibbs K),hu,hv,gibbs_entropy H,gibbs_entropy K]

theorem round_stability (hd : G.Admissible g.d g.D) (hm : Mesh g.S g.D ε) (he : 0 ≤ ε) :
    |G.P - (G.round g).P| ≤ (g.d:ℝ)*ε := by
  have hh (y : G.V → Spin b) : |G.energy y - (G.round g).energy y| ≤ (Fintype.card G.A:ℝ)*ε := by
    have ht (a : G.A) : |G.term y a - (G.round g).term y a| ≤ ε := by
      rw [term_eq,term_eq,round_read]
      exact (GridBox.rep_close (hd.good a) hm).2 _
    unfold energy
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun a _ => ht a)).trans_eq ?_)
    rw [sum_const,nsmul_eq_mul,card_univ]
  have hc : (Fintype.card G.A : ℝ) ≤ G.n*g.d := by
    exact_mod_cast G.net.count_factors hd.degree G.scope_pos
  change |log (partition G.energy) / G.n - log (partition (G.round g).energy) / G.n| ≤ _
  rw [← sub_div,abs_div,abs_of_pos G.n_pos,div_le_iff₀ G.n_pos]
  exact (partition_stability hh).trans ((mul_le_mul_of_nonneg_right hc he).trans_eq (by ring))

end
end Cycles.System
