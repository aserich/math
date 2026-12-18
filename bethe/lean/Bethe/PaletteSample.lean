module
public import Bethe.PaletteStable

@[expose] public section
namespace Bethe.PaletteCount
noncomputable section
open Real Finset Filter Topology Graph
open scoped Classical
open Bethe.Tree MeasureTheory
variable {T : Bethe.Tree} {X : Type} [Fintype X] {d : ℕ}
  {p : T.V → X → ℝ} {ε δ η C : ℝ} {f : T.V → ℝ}

theorem rich (hd : T.Cap d) (P : Paint) (n : ℕ) (hδ : 0 < δ) (he : 0 < ε)
    (hη : 0 < η) (mp : ∀ a, Measurable fun v => p v a) (hp : ∀ v, Law (p v))
    (mf : Measurable f) (hC : 0 ≤ C) (hf : ∀ v, |f v| ≤ C) :
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (v : J → T.V)
      (e : Equiv.Perm (T.Stub v)), T.Models P (n+1) δ v ∧ Paired P n v e ∧
      (∀ z x, |p (v (e z).1) x - p (T.move (v z.1) z.2.val) x| < η) ∧
      (∫ x, f x ∂T.μ) ≤ (∑ j, f (v j))/(Fintype.card J:ℝ)+ε := by
  obtain ⟨R,hR⟩ := fine_exists 1 hη
  obtain ⟨U,hU⟩ := fine_exists (2*C) (by positivity : 0 < ε/3)
  obtain ⟨Q,rfl,hQ⟩ := hU.extend (by positivity)
  let tag (v : T.V) := (Q.mark (f v+C), fun i : X => R.mark (p v i))
  have mt : Measurable tag := (Q.meas.comp (mf.add_const C)).prodMk
    (Measurable.of_eval (fun i => R.meas.comp (mp i)))
  have ft : (Set.range tag).Finite :=
    (Q.small.prod (Set.Finite.pi' (fun _ : X => R.small))).subset
      (by rintro _ ⟨v,rfl⟩;exact ⟨Set.mem_range_self _,fun _ => Set.mem_range_self _⟩)
  let A : Tags T := ⟨number ∘ tag,meas_discrete number mt,(ft.image number).subset
    (by rintro _ ⟨v,rfl⟩;exact ⟨_,Set.mem_range_self _,rfl⟩)⟩
  let t := min δ (ε/3/(C+1))
  obtain ⟨J,fj,nj,v,e,hm,ha,hb,ht⟩ := A.sample P hd n (by unfold t; positivity : 0 < t)
  refine ⟨J,fj,nj,v,e,⟨hm.1,fun g h h' => (hm.2 g h h').trans_le (min_le_left _ _)⟩,ha,?_,?_⟩
  · intro z i
    exact hR _ ((hp _).mem i) _ ((hp _).mem i)
      (congrFun (Prod.mk.inj (number_inj (hb z))).2 i)
  let g (x : T.V) := Q.eval (f x+C)-C
  have mg : Measurable g := (Q.meas_eval.comp (mf.add_const C)).sub_const C
  have hg x : |g x| ≤ C := by
    have hh := hQ.bounds (Q.mark (f x+C))
    unfold g Palette.eval
    rw [abs_le];constructor <;> linarith only [hh.1,hh.2]
  have hx x : |f x-g x| < ε/3 := by
    have hm : f x+C ∈ Set.Icc (0:ℝ) (2*C) := by
      constructor <;> linarith only [(abs_le.mp (hf x)).1,(abs_le.mp (hf x)).2]
    unfold g; rw [show f x-(Q.eval (f x+C)-C) = f x+C-Q.eval (f x+C) by ring]
    exact hQ.near _ hm
  have ht' := ht (fun x => g x/(C+1))
    (fun x y h => by
      have he : Q.mark (f x+C) = Q.mark (f y+C) := (Prod.mk.inj (number_inj h)).1
      simp only [g,Palette.eval,he])
    (fun x => by rw [abs_div,abs_of_pos (by positivity : 0 < C+1),div_le_iff₀ (by positivity)]
                 linarith only [hg x])
  rw [← sum_div,div_right_comm,integral_div,← sub_div,abs_div,abs_of_pos (by positivity : 0 < C+1)] at ht'
  have hl := (abs_lt.mp ((div_lt_div_iff_of_pos_right (by positivity : 0 < C+1)).mp
    (ht'.trans_le (min_le_right _ _)))).1
  have hi := int_bound mg hg (μ:=T.μ)
  have hu := integral_mono (int_bound mf hf (μ:=T.μ)) (hi.add (integrable_const (ε/3)))
    (fun x => by change f x ≤ g x + ε/3;linarith only [(abs_lt.mp (hx x)).2])
  simp only [Pi.add_apply] at hu
  rw [integral_add hi (integrable_const _)] at hu
  simp only [integral_const,probReal_univ,one_smul] at hu
  have hn : 0 < (Fintype.card J:ℝ) := by positivity
  have hs : (∑ j, g (v j))/(Fintype.card J:ℝ) ≤ (∑ j, f (v j))/(Fintype.card J:ℝ) + ε/3 := by
    rw [div_le_iff₀ hn,add_mul,div_mul_cancel₀ _ hn.ne',mul_comm (ε/3),← nsmul_eq_mul,← card_univ,
      ← sum_const,← sum_add_distrib]
    exact sum_le_sum fun j _ => by linarith only [(abs_lt.mp (hx (v j))).1]
  linarith only [hu,hl,hs]
end
end Bethe.PaletteCount
