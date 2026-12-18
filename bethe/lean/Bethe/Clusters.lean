module
public import Bethe.Blocks

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Channel
open scoped Classical

def spin (c t : ℝ) := exp t / (exp t + c)

variable {c t s : ℝ}

theorem spin_pos (hc : 0 < c) (t : ℝ) : 0 < spin c t := by unfold spin; positivity

theorem spin_lt (hc : 0 < c) (t : ℝ) : spin c t < 1 :=
  (div_lt_iff₀ (by positivity : 0 < exp t+c)).mpr (by linarith)

theorem spin_strict (hc : 0 < c) : StrictMono (spin c) := by
  intro s t h
  unfold spin
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_lt_mul_of_pos_right (exp_lt_exp.mpr h) hc]

@[simp] theorem spin_zero (c : ℝ) : spin c 0 = floorProb c := by simp [spin,floorProb]

theorem spin_allowed (hc : 0 < c) (ht : 0 ≤ t) : Allowed c (spin c t) :=
  ⟨(spin_zero _).symm.trans_le ((spin_strict hc).monotone ht),(spin_lt hc _).le⟩

theorem spin_down (hc : 0 < c) (t : ℝ) :
    (1-spin c t)*(exp t+c) = c := by unfold spin; field_simp; ring

theorem spin_up (hc : 0 < c) (t : ℝ) : spin c t*(exp t+c) = exp t :=
  div_mul_cancel₀ _ (by positivity)

namespace Graph

variable (G : Graph)

def clusters (c : ℝ) (b : G.V → ℝ) (A : Finset G.E) :=
  ∏ C ∈ G.comps A, (exp (∑ i ∈ C, b i)+c)

def color (c : ℝ) (b : G.V → ℝ) (A : Finset G.E) (i : G.V) :=
  spin c (∑ v ∈ G.comp A i, b v)

def ratio (c : ℝ) (b : G.V → ℝ) (A : Finset G.E) (e : G.E) :=
  if G.conn A (G.left e) (G.right e) then (1:ℝ)
  else same c (G.color c b A (G.left e)) (G.color c b A (G.right e))

def weight (c : ℝ) (b : G.V → ℝ) (w : G.E → ℝ) (A : Finset G.E) :=
  (∏ e ∈ A, w e) * G.clusters c b A

def Zsub (c : ℝ) (b : G.V → ℝ) (w : G.E → ℝ) (F : Finset G.E) :=
  ∑ A ∈ F.powerset, G.weight c b w A

/-- Equation (1), with c = q-1. -/
def Z (c : ℝ) (b : G.V → ℝ) (w : G.E → ℝ) := ∑ A, G.weight c b w A

def P (c : ℝ) (b : G.V → ℝ) (w : G.E → ℝ) :=
  (log (G.Z c b w) - ∑ e, log (1+w e)) / G.n

variable {G}
variable {A B F : Finset G.E} {e : G.E} {v u : G.V}
  {b : G.V → ℝ} {w : G.E → ℝ}


theorem clusters_pos (hc : 0 < c) (b : G.V → ℝ) (A : Finset G.E) :
    0 < G.clusters c b A := prod_pos fun _ _ => by positivity

theorem color_allowed (hc : 0 < c) (hb : 0 ≤ b) (A : Finset G.E) (i : G.V) :
    Allowed c (G.color c b A i) := spin_allowed hc (sum_nonneg fun v _ => hb v)

theorem color_mono (hc : 0 < c) (hb : 0 ≤ b) (i : G.V) (h : A ⊆ B) :
    G.color c b A i ≤ G.color c b B i :=
  (spin_strict hc).monotone (sum_le_sum_of_subset_of_nonneg (comp_mono i h) (fun v _ _ => hb v))

theorem ratio_allowed (hc : 0 < c) (hb : 0 ≤ b) (A : Finset G.E) (e : G.E) :
    Allowed c (G.ratio c b A e) := by
  unfold ratio; split
  · exact one_allowed hc
  have hl := color_allowed hc hb A (G.left e)
  have hr := color_allowed hc hb A (G.right e)
  exact ⟨(same_floor hc _).symm.trans_le (same_mono hc hr hl.1),
    (same_le hc (hl.unit hc) hr).trans hr.2⟩

theorem ratio_mono (hc : 0 < c) (hb : 0 ≤ b) (e : G.E) (h : A ⊆ B) :
    G.ratio c b A e ≤ G.ratio c b B e := by
  by_cases hB : G.conn B (G.left e) (G.right e)
  · exact (ratio_allowed hc hb A e).2.trans_eq (by simp [ratio,hB])
  have hA : ¬ G.conn A (G.left e) (G.right e) := fun p => hB (p.mono h)
  simp only [ratio,ite_eq_right hA,ite_eq_right hB]
  exact same_mono₂ hc (color_allowed hc hb A _) (color_allowed hc hb B _)
    (color_mono hc hb _ h) (color_mono hc hb _ h)

theorem clusters_insert (hc : 0 < c) (b : G.V → ℝ) (A : Finset G.E) (e : G.E) :
    G.clusters c b (insert e A) = G.clusters c b A * G.ratio c b A e := by
  by_cases ht : G.conn A (G.left e) (G.right e)
  · have h : G.comps (insert e A) = G.comps A :=
      congrArg (fun f => univ.image f) (funext (comp_insert_of_conn ht))
    simp [clusters,h,ratio,ht]
  rw [ratio,ite_eq_right ht,clusters,clusters,prod_after,prod_before ht,sum_union (comp_disjoint ht),exp_add]
  have he (s t : ℝ) : exp s * exp t + c =
      (exp s+c)*(exp t+c)*same c (spin c s) (spin c t) := by
    unfold same spin
    field_simp
    ring
  rw [he]
  unfold color
  ring

theorem weight_nn (hc : 0 < c) (b : G.V → ℝ) (hw : 0 ≤ w) (A : Finset G.E) :
    0 ≤ G.weight c b w A :=
  mul_nonneg (prod_nonneg (fun e _ => hw e)) (clusters_pos hc b A).le

theorem weight_insert (hc : 0 < c) (b : G.V → ℝ) (w : G.E → ℝ) (he : e ∉ A) :
    G.weight c b w (insert e A) = G.weight c b w A * (w e * G.ratio c b A e) := by
  rw [weight,prod_insert he,clusters_insert hc,weight]; ring

theorem Zsub_pos (hc : 0 < c) (b : G.V → ℝ) (hw : 0 ≤ w) (F : Finset G.E) :
    0 < G.Zsub c b w F := by
  refine sum_pos' (fun A _ => weight_nn hc b hw A) ⟨∅,mem_powerset.mpr (empty_subset F),?_⟩
  rw [weight,Finset.prod_empty,one_mul]
  exact clusters_pos hc b _

@[simp] theorem Zsub_all (c : ℝ) (b : G.V → ℝ) (w : G.E → ℝ) :
    G.Zsub c b w univ = G.Z c b w := by simp [Zsub,Z]

theorem Z_pos (hc : 0 < c) (b : G.V → ℝ) (hw : 0 ≤ w) :
    0 < G.Z c b w := Zsub_all _ _ _ ▸ Zsub_pos hc b hw univ

theorem Zsub_insert (hc : 0 < c) (b : G.V → ℝ) (w : G.E → ℝ) (he : e ∉ F) :
    G.Zsub c b w (insert e F) =
    ∑ A ∈ F.powerset, G.weight c b w A * (1+w e * G.ratio c b A e) := by
  rw [Zsub,sum_powerset_insert he,← sum_add_distrib]
  apply sum_congr rfl
  intro A hA
  rw [weight_insert hc b w (show e ∉ A from fun h => he (mem_powerset.mp hA h))]
  ring

end Graph
end
end Bethe
