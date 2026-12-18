module
public import Bethe.Insertion

@[expose] public section
namespace Bethe.Graph
noncomputable section
open Finset Real Channel
open scoped Classical

variable {G : Graph} {A B F : Finset G.E} {e : G.E} {v u : G.V}
  {c : ℝ} {b : G.V → ℝ} {w : G.E → ℝ}

def Trial (c : ℝ) (p : G.V → ℝ) : Prop := ∀ v, Allowed c (p v)

variable (G)
def bulk (c : ℝ) (b p : G.V → ℝ) := ∑ i, site c (b i) (p i)

def value (c : ℝ) (b : G.V → ℝ) (w : G.E → ℝ) (p : G.V → ℝ) :=
  (G.bulk c b p + ∑ e, K c (w e) (p (G.left e)) (p (G.right e))) / G.n

def scores (c : ℝ) (b : G.V → ℝ) (w : G.E → ℝ) :=
  {z | ∃ p : G.V → ℝ, Trial (G:=G) c p ∧ G.value c b w p = z}

/-- Finite normalized binary Bethe value, with one probability per vertex. -/
def Bval (c : ℝ) (b : G.V → ℝ) (w : G.E → ℝ) := sSup (G.scores c b w)
variable {G} {p : G.V → ℝ}

theorem bump_bulk (c : ℝ) (b p : G.V → ℝ) (v : G.V) (t : ℝ) :
    G.bulk c (bump b v t) p = G.bulk c b p + p v * t := by
  have he (i : G.V) : site c (bump b v t i) (p i) =
      site c (b i) (p i) + if v = i then p i*t else 0 := by
    unfold site bump; split <;> ring
  simp [bulk,he,sum_add_distrib]

theorem no_edge (hc : 0 < c) (b : G.V → ℝ) (w : G.E → ℝ) (hp : Trial (G:=G) c p) :
    G.bulk c b p ≤ log (G.Zsub c b w ∅) := by
  simp only [Zsub,powerset_empty,sum_singleton,weight,Finset.prod_empty,one_mul,clusters,
    Graph.prod_empty,sum_singleton]
  rw [Real.log_prod (fun _ _ => by positivity)]
  exact sum_le_sum fun i _ => site_bound hc _ ((hp i).unit hc)

/-- The induction keeps the original trial while changing the external field.
The edge increment only uses the marginal on the first endpoint. -/
theorem lower_partial (hc : 0 < c) (hb : 0 ≤ b) (hw : 0 ≤ w) (hp : Trial (G:=G) c p)
    (F : Finset G.E) :
    G.bulk c b p + ∑ e ∈ F, L c (w e) (p (G.left e)) (p (G.right e)) ≤
    log (G.Zsub c b w F) := by
  induction F using Finset.induction_on generalizing b with
  | empty => rw [sum_empty,add_zero]; exact no_edge hc b w hp
  | @insert e F he ih =>
    obtain ⟨x,y,hx,hy,h⟩ := insertion hc hb hw he (hp (G.left e)) (hp (G.right e))
    have hh := ih (fields_nn hc hb (hw e) hx hy e)
    unfold fields at hh h
    rw [bump_bulk,bump_bulk] at hh
    rw [sum_insert he]
    linarith only [h,hh]

theorem value_le (hc : 0 < c) (hb : 0 ≤ b) (hw : 0 ≤ w) (hp : Trial (G:=G) c p) :
    G.value c b w p ≤ G.P c b w := by
  have h := lower_partial hc hb hw hp univ
  rw [Zsub_all] at h
  unfold value P K
  rw [sum_sub_distrib,← add_sub_assoc]
  exact div_le_div_of_nonneg_right (sub_le_sub h le_rfl) G.n_pos.le

theorem scores_ne (hc : 0 < c) (b : G.V → ℝ) (w : G.E → ℝ) :
    (G.scores c b w).Nonempty := ⟨_,fun _ => 1,fun _ => one_allowed hc,rfl⟩

theorem scores_bdd (hc : 0 < c) (hb : 0 ≤ b) (hw : 0 ≤ w) :
    BddAbove (G.scores c b w) := by
  refine ⟨G.P c b w,?_⟩
  rintro _ ⟨_,hp,rfl⟩
  exact value_le hc hb hw hp

theorem le_B (hc : 0 < c) (hb : 0 ≤ b) (hw : 0 ≤ w) (hp : Trial (G:=G) c p) :
    G.value c b w p ≤ G.Bval c b w :=
  le_csSup (scores_bdd hc hb hw) ⟨_,hp,rfl⟩

theorem B_le {r : ℝ} (hc : 0 < c)
    (h : ∀ p, Trial (G:=G) c p → G.value c b w p ≤ r) : G.Bval c b w ≤ r := by
  apply csSup_le (scores_ne hc b w)
  rintro _ ⟨_,hp,rfl⟩
  exact h _ hp

theorem lower (hc : 0 < c) (hb : 0 ≤ b) (hw : 0 ≤ w) : G.Bval c b w ≤ G.P c b w :=
  B_le hc fun _ hp => value_le hc hb hw hp

/-- Theorem 1, finite lower bound for real q > 1. Includes arbitrary finite
multigraphs, nonnegative fields, zero weights and self-loops. -/
theorem finite_lower {q : ℝ} (hq : 1 < q) (hb : 0 ≤ b) (hw : 0 ≤ w) :
    G.Bval (q-1) b w ≤ G.P (q-1) b w :=
  lower (sub_pos.mpr hq) hb hw

end
end Bethe.Graph
