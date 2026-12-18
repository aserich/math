module
public import Bethe.RationalBeliefs

@[expose] public section
namespace Bethe.PaletteCount
noncomputable section
open Real Finset Filter Topology Graph
open scoped Classical
variable {G : Graph} {X : Type} [Fintype X] [DecidableEq X]
variable (M : Model G) (plus : X) {p : G.V → X → ℝ} {r : G.E → X × X → ℝ}

def site (b : ℝ) (x : X → ℝ) := ent x + gain x (pin plus b)
def edge (w : ℝ) (y : X × X → ℝ) :=
  ent y + gain y (equal w) - (ent (rows y) + ent (cols y)) - log (1+w)
def score (p : G.V → X → ℝ) (r : G.E → X × X → ℝ) :=
  ((∑ i, site plus (M.b i) (p i)) + ∑ e, edge (M.w e) (r e))/G.n

theorem pressure_bound (hc : M.c = (Fintype.card X:ℝ)-1) (h : Trial G p r) :
    score M plus p r ≤ M.pressure := by
  obtain ⟨m,u,v,hm,hp,hu,h₁,h₂⟩ := approximate h
  have hsite i := vol_limit hm (fun k => (hu k).site i) (h₁ i)
  have hpair e := vol_limit hm (fun k => (hu k).pair e) (h₂ e)
  have ha := tendsto_finsetSum univ (fun i _ =>
    (hsite i).add (block_limit (h₁ i) (pin plus (M.b i))))
  have hb := tendsto_finsetSum univ (fun e _ =>
    ((hpair e).add (block_limit (h₂ e) (equal (M.w e)))).sub
      ((hsite (G.left e)).add (hsite (G.right e))))
  rw [score,Model.pressure,P,div_le_div_iff_of_pos_right G.n_pos]
  simp only [edge,← h.left,← h.right]
  rw [sum_sub_distrib,← add_sub_assoc]
  apply sub_le_sub_right
  apply le_of_tendsto (ha.add hb)
  exact Eventually.of_forall fun k => by
    have : NeZero (m k) := ⟨(hp k).ne'⟩
    exact log_bound M plus hc (hu k)

omit [DecidableEq X] in
theorem Trial.pull (h : Trial G p r) {m : ℕ} [NeZero m] (σ : G.Sheets m) :
    Trial (G.lift σ) (p ∘ Prod.fst) (r ∘ Prod.fst) :=
  ⟨⟨fun i => h.site i.1,fun e => h.left e.1,fun e => h.right e.1⟩,
    fun i => h.prob i.1,fun e => h.joint e.1⟩

theorem upper (hc : M.c = (Fintype.card X:ℝ)-1) (h : Trial G p r) :
    score M plus p r ≤ M.bethe := by
  rw [M.cover_inf]
  apply le_csInf
  · exact ⟨_,0,fun _ => Equiv.refl _,rfl⟩
  rintro _ ⟨n,σ,rfl⟩
  refine le_trans (le_of_eq ?_) (pressure_bound (M.lifted σ) plus hc (h.pull σ))
  rw [score,score,lift_n]
  simp only [lift,Model.lifted,Function.comp_apply,Fintype.sum_prod_type,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum,← mul_add]
  rw [mul_comm G.n,mul_div_mul_left _ _ (by positivity)]
end
end Bethe.PaletteCount
