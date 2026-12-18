module

public import OddSpin.HjTower

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped BigOperators NNReal

namespace OddSpin.HJ
noncomputable section

/-! Parameterize positive semidefinite path increments by their square
roots, keeping the values themselves as the spatial variables. -/
variable {K : ℕ} [NeZero K]
abbrev Diags (K : ℕ) := Fin K → V3
def lastK (K : ℕ) [NeZero K] : Fin K := ⟨K-1,Nat.sub_lt (NeZero.pos _) one_pos⟩

theorem le_lastK (j : Fin K) : j ≤ lastK K := by
  change j.val ≤ K-1; omega

def path (C : Stack K) : Stack K :=
  fun i a b => ∑ j ∈ Finset.Iic i, dot (C j a) (C j b)/2

def Grid (K : ℕ) := Set.range (path (K:=K))

abbrev PointK (K : ℕ) := ↥(Grid K)
def present (C : Stack K) : PointK K := ⟨path C,C,rfl⟩
def diagonal (q : PointK K) : Diags K := fun j i => q.val j i i
def avgK (u : Diags K) (i : Fin 3) : ℝ := (∑ j, u j i)/(K:ℝ)
def finalK (u : Diags K) := u (lastK K) 2

omit [NeZero K] in
lemma path_cts : Continuous (path (K:=K)) := by
  unfold path dot;fun_prop

omit [NeZero K] in
lemma present_cts : Continuous (present (K:=K)) := path_cts.subtype_mk _

omit [NeZero K] in
lemma diagonal_cts : Continuous (diagonal (K:=K)) := by
  exact continuous_pi fun j => continuous_pi fun i =>
    (continuous_apply i).comp ((continuous_apply i).comp ((continuous_apply j).comp continuous_subtype_val))

omit [NeZero K] in
lemma avg_cts (i : Fin 3) : Continuous (fun q : PointK K => avgK (diagonal q) i) := by
  exact (show Continuous (fun u : Diags K => avgK u i) by unfold avgK;fun_prop).comp diagonal_cts

lemma final_cts : Continuous (fun q : PointK K => finalK (diagonal q)) := by
  exact (show Continuous (finalK (K:=K)) by unfold finalK;fun_prop).comp diagonal_cts

omit [NeZero K] in
lemma path_diag (C : Stack K) (j : Fin K) (i : Fin 3) :
    diagonal (present C) j i = ∑ r ∈ Finset.Iic j, (varRow (C r i):ℝ)/2 := by
  simp only [diagonal,present,path,dot,varRow,energy,sq]
  rfl

omit [NeZero K] in
lemma diag_nn (q : PointK K) (j : Fin K) (i : Fin 3) : 0 ≤ diagonal q j i := by
  obtain ⟨_,C,rfl⟩ := q
  rw [show (⟨path C,_⟩ : PointK K) = present C from rfl, path_diag]
  exact Finset.sum_nonneg fun _ _ => by positivity

theorem finish_eq (C : Stack K) (i : Fin 3) :
    finish C i = diagonal (present C) (lastK K) i := by
  rw [path_diag, show Finset.Iic (lastK K) = Finset.univ by
    ext j; simp [le_lastK]]
  simp only [finish,totalV,levels,List.map_ofFn,List.sum_ofFn,Function.comp_apply,
    NNReal.coe_sum, Finset.sum_div]

lemma sum_tails (f : Fin K → ℝ) :
    (∑ j, ∑ r ∈ Finset.Iic j, f r)/(K:ℝ) = ∑ r, (1-exponentK r)*f r := by
  have he (j : Fin K) : (∑ r ∈ Finset.Iic j, f r) = ∑ r, if r ≤ j then f r else 0 := by
    rw [← Finset.sum_filter]
    congr 1;ext;simp
  simp_rw [he]
  rw [Finset.sum_comm,Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.sum_filter,
    show (Finset.univ.filter (fun j => r ≤ j)) = Finset.Ici r by ext; simp,
    Finset.sum_const,Fin.card_Ici,nsmul_eq_mul,Nat.cast_sub r.isLt.le]
  have hk : (0:ℝ)<K := by exact_mod_cast NeZero.pos K
  unfold exponentK; field_simp

theorem avg_eq (C : Stack K) (i : Fin 3) :
    avgK (diagonal (present C)) i = finish C i - cost (levels C) i := by
  unfold avgK
  simp_rw [path_diag]
  rw [sum_tails]
  simp only [finish,totalV,cost,levels,List.map_ofFn,List.sum_ofFn,Function.comp_apply,
    NNReal.coe_sum,Finset.sum_div,←Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

end
end OddSpin.HJ

