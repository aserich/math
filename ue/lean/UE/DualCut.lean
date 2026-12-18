module
public import UE.Layer

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {k n m l j T : ℕ}
  {a b c t r p s ε δ γ : ℝ} {S : Finset V} {x y : Table V m k}

theorem level_inside (u : V → ℝ) (x : Row V k) (j : Fin k)
    (hj : ∀ i, u (x j) ≤ u (x i)) (t : ℝ) :
    inside x (level u t) = mask (t ≤ u (x j)) := by
  have he : (∀ i, x i ∈ level u t) ↔ t ≤ u (x j) :=
    ⟨fun h => level_mem.mp (h j), fun h i => level_mem.mpr (h.trans (hj i))⟩
  simp [inside,he,mask_def]

theorem dual_cut (x : Table V m k) (b : ℝ) (u : V → ℝ)
    (hu : ∀ v, u v ∈ Set.Icc (0:ℝ) 1) (f : Fin m → Fin k)
    (hf : ∀ e i, u (x e (f e)) ≤ u (x e i)) :
    ∃ t > 0, (∑ e, u (x e (f e))) - b*(∑ v, u v) ≤ balance x b (level u t) := by
  classical
  let F := univ.filter (fun S : Finset V => ∃ t > 0, level u t = S)
  have he : (∅ : Finset V) ∈ F := by
    refine mem_filter.mpr ⟨mem_univ _,2,by norm_num,?_⟩
    ext v
    rw [level_mem]
    exact iff_of_false (by linarith only [(hu v).2]) (notMem_empty v)
  obtain ⟨S,hS,hs⟩ := F.exists_max_image (balance x b) ⟨_,he⟩
  obtain ⟨t,ht,ht'⟩ := (mem_filter.mp hS).2
  refine ⟨t,ht,?_⟩
  rw [ht']
  have hb : 0 ≤ balance x b S := by
    simpa [balance] using (grant_nn x ∅ b).trans (hs _ he)
  let w : V ⊕ Fin m → ℝ := Sum.elim (fun _ => -b) (fun _ => 1)
  let z : V ⊕ Fin m → ℝ := Sum.elim u (fun e => u (x e (f e)))
  have hz : ∀ i ∈ univ, z i ∈ Set.Icc (0:ℝ) 1 := by
    rintro (v|e) _ <;> apply hu
  have hl (t : ℝ) (ht : 0 < t) :
      ∑ i, w i * mask (t ≤ z i) ≤ balance x b S := by
    refine le_trans ?_ (hs (level u t) (mem_filter.mpr ⟨mem_univ _,t,ht,rfl⟩))
    simp only [Fintype.sum_sum_type,w,z,Sum.elim_inl,Sum.elim_inr,one_mul,
      balance_apply,level_card,Finset.mul_sum]
    exact add_le_add le_rfl (sum_le_sum fun e _ => (level_inside u (x e) (f e) (hf e) t).ge)
  have hh := layers w univ z zero_le_one hb hz hl
  simp only [Fintype.sum_sum_type,w,z,Sum.elim_inl,Sum.elim_inr,one_mul,
    ← Finset.mul_sum,mul_one] at hh
  linarith only [hh]

end
end UE

