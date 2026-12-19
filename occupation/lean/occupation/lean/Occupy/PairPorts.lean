module
public import Occupy.Paint

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
variable {n d m k l h L M j : ℕ}
variable {T U V : Pattern n d m k} {a b : Edge n d m k}
variable {X : Rep n d m k l} {D : Rep n d m k h}
variable {C : Type} [Fintype C] [DecidableEq C] {w : C → ℕ}
variable {e : Ports n d ≃ Ports m k}

omit [Fintype C] in
theorem distinct_ports {I : Type} [Fintype I] [DecidableEq I] (v : I → C) (a b : C) :
    ((univ.filter (fun z : I × I => v z.1 = a ∧ v z.2 = b ∧ z.1 ≠ z.2)).card:ℝ)
      = pop v a * ((pop v b:ℝ) - if a=b then (1:ℝ) else 0) := by
  rw [← sum_boole,Fintype.sum_prod_type,pop,← sum_boole,sum_mul]
  apply sum_congr rfl
  intro i _
  by_cases hi : v i = a
  · have he (j : I) : (if v i = a ∧ v j = b ∧ i ≠ j then (1:ℝ) else 0) =
        (if v j = b then (1:ℝ) else 0) - (if i=j then (if a=b then (1:ℝ) else 0) else 0) := by
      by_cases hj : i = j
      · subst j; simp [hi]
      · simp [hi,hj]
    simp_rw [he]
    rw [sum_sub_distrib,sum_boole,Fintype.sum_ite_eq,ite_eq_left hi,one_mul,pop]
  · simp [hi]

namespace Paint
variable (p : Paint n d m k w)

def localSet (a b : C) :=
  univ.filter (fun q : Side n d × Side m k =>
    p.vertex q.1.1 = a ∧ q.1.2.1 ≠ q.1.2.2 ∧ p.factor q.2.1 q.2.2.1 = a ∧
      p.factor q.2.1 q.2.2.2 = b ∧ q.2.2.1 ≠ q.2.2.2)

omit [Fintype C] in
theorem local_card (a b : C) :
    ((p.localSet a b).card:ℝ) = (m * (w a:ℝ))^2 * ((d:ℝ)-1) * transferK w a b := by
  let V := univ.filter (fun i : Fin n => p.vertex i = a)
  let P := univ.filter (fun x : Fin d × Fin d => x.1 ≠ x.2)
  let F := univ.filter (fun s : Side m k => p.factor s.1 s.2.1 = a ∧
        p.factor s.1 s.2.2 = b ∧ s.2.1 ≠ s.2.2)
  have he : p.localSet a b = (V ×ˢ P) ×ˢ F := by ext; simp [V,P,F,localSet,and_assoc]
  have hv : V.card = pop p.vertex a := rfl
  have hp : (P.card:ℝ) = (d:ℝ)*(d-1:ℝ) := by
    have := distinct_ports (fun _ : Fin d => ()) () ()
    simpa [pop,P] using this
  have hf : (F.card:ℝ) = (m:ℝ) * ((w a:ℝ) * transferK w a b) := by
    unfold F
    rw [← sum_boole,Fintype.sum_prod_type]
    have h (i : Fin m) : (∑ z : Fin k × Fin k, if p.factor i z.1 = a ∧
        p.factor i z.2 = b ∧ z.1 ≠ z.2 then (1:ℝ) else 0) = (w a:ℝ)*transferK w a b := by
      rw [sum_boole,distinct_ports,p.fac_count,p.fac_count]
      rfl
    rw [sum_congr rfl (fun i _ => h i),sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin]
  rw [he,card_product,card_product,hv,Nat.cast_mul,Nat.cast_mul,hf,hp]
  have hd : (d:ℝ) * pop p.vertex a = (m:ℝ)*w a := by exact_mod_cast p.var_count a
  linear_combination ((d:ℝ)-1)*m*w a*transferK w a b * hd
end Paint
end
end Occupy
