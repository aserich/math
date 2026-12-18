module
public import UE.Ordering

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section

open scoped Classical
variable {A M V D : Type} [Fintype A] [Fintype M] [Fintype V] [Fintype D]
  {k n m l j q : ℕ} {a b c t r p s ε δ : ℝ} {W : Rules A M k}
variable [DecidableEq A] [DecidableEq V]

omit [DecidableEq V] in
theorem emb_sum (f : Row V k → ℝ) :
    (∑ e : Fin k ↪ V, f e.toFun) = ∑ u ∈ allowed True V k, f u := by
  refine sum_bij (fun e _ => e.toFun) (fun e _ => ?_)
    (fun e _ g _ he => Function.Embedding.ext (congrFun he)) ?_ (fun _ _ => rfl)
  · simpa [allowed] using e.injective
  intro u hu
  exact ⟨⟨u,by simpa [allowed] using hu⟩,mem_univ _,rfl⟩

theorem emb_slots [Nonempty V] [Nonempty (Fin k ↪ V)]
    (hk : k ≤ Fintype.card V) :
    (uniformLaw (Fin k ↪ V)).image (fun e => e.toFun) = slots .distinct V k := by
  have hc : (Fintype.card (Fin k ↪ V):ℝ) = (allowed True V k).card := by
    simpa using emb_sum (V := V) (k := k) (fun _ => 1)
  apply Dist.ext_E
  intro f
  rw [Dist.image_E,uniformLaw,Dist.uniform_E,hc,emb_sum,div_eq_inv_mul,Finset.mul_sum]
  have hs : style True = .distinct := by simp [style]
  rw [← hs,Dist.E]
  simp_rw [uniform_rows _ hk]
  simp only [ite_mul,zero_mul,← sum_filter]
  simp

theorem injection_price [Nonempty V] [Nonempty (Fin k ↪ V)]
    (hk : k ≤ Fintype.card V) (f : Row V k → ℝ) (hf : ∀ u, 0 ≤ f u) :
    distinctChance V k * (uniformLaw (Fin k ↪ V)).E (fun e => f e.toFun) ≤
      (iid (uniformLaw V) k).E f := by
  rw [← Dist.image_E _ (fun e : Fin k ↪ V => e.toFun),emb_slots hk,slots,
    distinctChance,chance,favor_E]
  exact Dist.mono _ fun x => mul_le_of_le_one_left (hf _) (mask_le _)

def rename (g : Equiv.Perm V) (e : Fin k ↪ V) :=
  e.trans g.toEmbedding

theorem uniform_action [Nonempty (Fin k ↪ V)] (u : Fin k ↪ V) (f : (Fin k ↪ V) → ℝ) :
    (uniformLaw (Equiv.Perm V)).E (fun g => f (rename g u)) =
    (uniformLaw (Fin k ↪ V)).E f := by
  let P := uniformLaw (Equiv.Perm V)
  let D := uniformLaw (Fin k ↪ V)
  have he (v : Fin k ↪ V) :
      P.E (fun g => f (rename g u)) = P.E (fun g => f (rename g v)) := by
    obtain ⟨h,hh⟩ := Equiv.Perm.exists_extending_pair u v u.injective v.injective
    refine (Dist.uniform_comp (Equiv.mulRight h) (fun g => f (rename g u))).symm.trans ?_
    apply Dist.eq
    intro g
    apply congrArg f
    exact Function.Embedding.ext fun i => congrArg g (hh i)
  rw [← D.const (P.E _)]
  refine (D.eq he).trans ?_
  rw [D.swap]
  refine Eq.trans (P.eq (g := fun _ => D.E f) (fun g => ?_)) (P.const _)
  exact Dist.uniform_comp (Equiv.embeddingCongr (Equiv.refl _) g) f

theorem uniform_prefix [Nonempty (Fin k ↪ V)] [Nonempty (Fin m ↪ V)]
    (i : Fin k ↪ Fin m) (f : (Fin k ↪ V) → ℝ) :
    (uniformLaw (Fin m ↪ V)).E (fun v => f (i.trans v)) =
    (uniformLaw (Fin k ↪ V)).E f := by
  obtain ⟨v⟩ := (inferInstance : Nonempty (Fin m ↪ V))
  exact (uniform_action v (fun w => f (i.trans w))).symm.trans (uniform_action (i.trans v) f)

end
end UE

