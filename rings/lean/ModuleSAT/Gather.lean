module
public import ModuleSAT.Certificate

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F : Type} [AddCommGroup G] [AddCommGroup F] [Fintype G] [Fintype F]
  {p : Dist (G →+ F)} {q : Dist F} {N k n m h l j : ℕ} [NeZero N]
  {χ : F →+ ZMod N} {d e : G →+ ZMod N} {y z u : ZMod N}
  {a : Mark G F k} {b : F} {D : Fin k → G →+ ZMod N}
  {W : Fin k → ZMod N} {M : Fin k → ℕ} {i : Fin k}
  {A B C : Instance G F k n m} {S T R : Finset (Fin m)} {r : Fin m}
  {ξ : Fin m → F →+ ZMod N} {U : Fin n → G →+ ZMod N}
  {W' : Fin n → ZMod N} {M' : Fin n → ℕ} {v : Fin k → Fin n}

variable {X Y : Type} [AddCommMonoid X]

def gather (v : Fin k → Fin n) (i : Fin k) (f : Fin n → X) (x : X) :=
  Function.extend v (fun j => if j = i then ((∑ t, f (v t)) + x) else 0) f

theorem gather_sum (hv : Function.Injective v) (i : Fin k) (f : Fin n → X) (x : X) :
    ∑ t, gather v i f x t = (∑ t, f t) + x := by
  let V := univ.image v
  have he (t) (ht : t ∈ Vᶜ) : gather v i f x t = f t :=
    Function.extend_apply' _ _ _ (by simpa [V] using ht)
  rw [← sum_compl_add_sum V,← sum_compl_add_sum V f,sum_congr rfl he,add_assoc]
  unfold V
  rw [sum_image hv.injOn,sum_image hv.injOn]
  simp [gather,hv.extend_apply]

theorem gather_in (hv : Function.Injective v) (i : Fin k) (f : Fin n → X) (x : X) (j : Fin k) :
    gather v i f x (v j) = if j = i then ((∑ t, f (v t)) + x) else 0 := hv.extend_apply _ _ _

def refreshed (v : Fin k → Fin n) (U : Fin n → G →+ ZMod N) (a : Mark G F k)
    (χ : F →+ ZMod N) := Function.extend v (fun j => U (v j) + χ.comp (a j)) U

omit [NeZero N] [Fintype F] [Fintype G] in
theorem refreshed_sum (hv : Function.Injective v) (U : Fin n → G →+ ZMod N)
    (a : Mark G F k) (χ : F →+ ZMod N) (x : Fin n → G) :
    (∑ t, refreshed v U a χ t (x t)) = (∑ t, U t (x t)) + χ (lin (a,v) x) := by
  let V := univ.image v
  have he (t) (ht : t ∈ Vᶜ) : refreshed v U a χ t (x t) = U t (x t) := by
    rw [refreshed,Function.extend_apply' _ _ _ (by simpa [V] using ht)]
  rw [← sum_compl_add_sum V,← sum_compl_add_sum V (fun t => U t (x t)),sum_congr rfl he,
    add_assoc]
  unfold V
  rw [sum_image hv.injOn,sum_image hv.injOn]
  simp [refreshed,hv.extend_apply,lin,map_sum,sum_add_distrib]

omit [NeZero N] in
theorem gather_step (hr : r ∈ S) (hi : Function.Injective (slots B r)) (ht : terminal B S r i)
    (hl : lawful p q B S) (hs : balanced B S ξ U)
    (h : ∀ t, produces p q k N (U t) (W' t) (M' t)) (t : Fin n) :
    produces p q k N (refreshed (slots B r) U (B r).1.1 (ξ r) t)
      (gather (slots B r) i W' (ξ r (B r).2) t) (gather (slots B r) i M' 1 t) := by
  by_cases hv : ∃ j, slots B r j = t
  · obtain ⟨j,rfl⟩ := hv
    rw [refreshed,hi.extend_apply,gather_in hi,gather_in hi]
    by_cases hj : j = i
    · subst j
      rw [ite_eq_left rfl,ite_eq_left rfl]
      exact produces.step (hl r hr).1 (hl r hr).2 (ξ r) i (fun j => h (slots B r j))
        (leaf_balance hi hr ht hs)
    rw [ite_eq_right hj,ite_eq_right hj,leaf_balance hi hr ht hs j hj]
    exact empty_tree _ _ _ _
  simp only [refreshed,gather,Function.extend_apply' _ _ _ hv]
  exact h _

end
end ModuleSAT

