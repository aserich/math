module
public import Bethe.WordCount

@[expose] public section
namespace Bethe.PaletteCount
noncomputable section
open Finset Real
open scoped Classical
variable {X : Type} [Fintype X] {m : ℕ}

def rows {S : Type} [AddCommMonoid S] (table : X × X → S) (i : X) := ∑ j, table (i,j)
def cols {S : Type} [AddCommMonoid S] (table : X × X → S) (j : X) := ∑ i, table (i,j)

theorem row_freq (z : Fin m → X × X) : freq (Prod.fst ∘ z) = rows (freq z) := by
  ext i;rw [freq_comp,Fintype.sum_prod_type]
  simp [rows,mul_ite]

theorem col_freq (z : Fin m → X × X) : freq (Prod.snd ∘ z) = cols (freq z) := by
  ext j;rw [freq_comp,Fintype.sum_prod_type]
  simp [cols,mul_ite]

omit [Fintype X] in
theorem reorder {x y : Fin m → X} (h : freq x = freq y) :
    ∃ σ : Equiv.Perm (Fin m), ∀ i, x i = y (σ i) := by
  apply bag_equiv.mp
  apply Multiset.ext.mpr
  intro i;rw [count_bag,count_bag];exact congrFun h i

def block (n : X → ℕ) (u : X → ℝ) := ∑ i, (n i:ℝ)*u i

theorem block_word {n : X → ℕ} (x : Fin m → X) (hx : freq x = n) (u : X → ℝ) :
    ∑ j, u (x j) = block n u := by
  rw [freq_eval,hx];simp only [block,nsmul_eq_mul]

def kernel (m : ℕ) (u : X × X → ℝ) (x y : Fin m → X) :=
  ∑ σ : Equiv.Perm (Fin m), exp (∑ i, u (x i,y (σ i)))

omit [Fintype X] in
theorem kernel_same (u : X × X → ℝ) {x y a b : Fin m → X}
    (hx : freq x = freq a) (hy : freq y = freq b) :
    kernel m u x y = kernel m u a b := by
  obtain ⟨s,hs⟩ := reorder hx
  obtain ⟨t,ht⟩ := reorder hy
  let E : Equiv.Perm (Equiv.Perm (Fin m)) :=
    ⟨fun σ => (s.symm.trans σ).trans t,fun σ => (s.trans σ).trans t.symm,
     fun σ => by ext i;simp,fun σ => by ext i;simp⟩
  apply Fintype.sum_equiv E
  intro σ
  congr 1
  exact Fintype.sum_equiv s _ _ (fun i => by simp [E,hs,ht])

theorem cost_one {n : X × X → ℕ} (u : X × X → ℝ) (σ : Equiv.Perm (Fin m)) :
    vol m n * exp (block n u) ≤
      ∑ x : Words m (rows n), ∑ y : Words m (cols n),
        exp (∑ i, u (x.val i,y.val (σ i))) := by
  let f (z : Words m n) : Words m (rows n) × Words m (cols n) :=
    (⟨Prod.fst ∘ z.val,by rw [row_freq,z.property]⟩,
     ⟨(Prod.snd ∘ z.val) ∘ σ.symm,by rw [freq_perm,col_freq,z.property]⟩)
  have ht (z : Words m n) (i : Fin m) : ((f z).1.val i,(f z).2.val (σ i)) = z.val i := by
    simp [f]
  have hi : Function.Injective f := by
    intro z z' h
    apply Subtype.ext
    funext i; rw [← ht z,← ht z',h]
  let F (p : Words m (rows n) × Words m (cols n)) := exp (∑ i, u (p.1.val i,p.2.val (σ i)))
  have he : (∑ j ∈ univ.image f, F j) = vol m n * exp (block n u) := by
    rw [sum_image hi.injOn]
    have he' (z : Words m n) : F (f z) = exp (block n u) := by
      unfold F; simp only [ht];rw [block_word _ z.property]
    simp only [he',sum_const,card_univ,nsmul_eq_mul,vol]
  rw [← he]
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => (exp_pos _).le)).trans_eq
    (Fintype.sum_prod_type F)

def payoff (m : ℕ) (n : X × X → ℕ) (u : X × X → ℝ) :=
  ((m.factorial:ℝ) * (vol m n * exp (block n u))) / (vol m (rows n)*vol m (cols n))

theorem kernel_bound {x y : Fin m → X} {n : X × X → ℕ}
    (u : X × X → ℝ) (hx : freq x = rows n) (hy : freq y = cols n) :
    payoff m n u ≤ kernel m u x y := by
  have hp := vol_pos (m:=m) (n:=rows n) (by rw [← hx];exact freq_sum x)
  have hq := vol_pos (m:=m) (n:=cols n) (by rw [← hy];exact freq_sum y)
  rw [payoff,div_le_iff₀ (mul_pos hp hq)]
  have h := sum_le_sum (s:=univ) fun σ _ => cost_one (n:=n) u (m:=m) σ
  rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul,sum_comm] at h
  refine h.trans_eq ?_
  have he (a : Words m (rows n)) :
      (∑ σ : Equiv.Perm (Fin m), ∑ b : Words m (cols n),
        exp (∑ i, u (a.val i,b.val (σ i)))) = vol m (cols n)*kernel m u x y := by
    rw [sum_comm]
    have hk (b : Words m (cols n)) : kernel m u a.val b.val = kernel m u x y :=
      kernel_same u (a.property.trans hx.symm) (b.property.trans hy.symm)
    change (∑ b : Words m (cols n), kernel m u a.val b.val) = _
    simp only [hk,sum_const,card_univ,nsmul_eq_mul,vol]
  simp only [he,sum_const,card_univ,nsmul_eq_mul,vol]; ring
end
end Bethe.PaletteCount
