module
public import ModuleSAT.Remainder

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F : Type} [AddCommGroup G] [AddCommGroup F] [Fintype G] [Fintype F]
  {k : ℕ} {p : Dist (G →+ F)} {q : Dist F} {w : Marks G F k} {n m h l j v : ℕ}
  {A B C : Instance G F k n m} {S T R : Finset (Fin m)} {r : Fin m}
  {J L : Finset (Finset (Fin m))} {V : Finset (Fin n)} {a b t u ε δ : ℝ}

variable [NeZero n]

theorem within_labels (w : Marks G F k) (q : Dist F)
    (S : Finset (Fin m)) (V : Finset (Fin n)) :
    chance (systemLaw w q n m) (fun B => verts B S ⊆ V) =
      (V.card / (n:ℝ)) ^ (k * S.card) := by
  have he (B : Instance G F k n m) :
      verts B S ⊆ V ↔ ∀ r ∈ S, ∀ j, slots B r j ∈ V := by
    refine ⟨fun h r hr j => h (slot_end B hr j),?_⟩
    intro h t ht
    obtain ⟨r,hr,j,rfl⟩ := mem_verts.mp ht
    exact h _ hr _
  rw [chance_congr _ he,systemLaw]
  unfold slots
  rw [iid_subset _ (fun x : Equation G F k n =>
    ∀ j, x.1.2 j ∈ V) S,pow_mul]
  have hh : chance (equations w q n) (fun x => ∀ j, x.1.2 j ∈ V) =
      chance (iid (uni n) k) (fun x => ∀ j, x j ∈ V) := by
    simp [chance,equations,rowLaw,Dist.prod_E]
  rw [hh,iid_every,uniform_set]

theorem crowded_bound (w : Marks G F k) (q : Dist F) (m j : ℕ) (hv : v ≤ n) :
    chance (systemLaw w q n m) (crowded j v) ≤
      (m:ℝ)^j * n^v * (v / (n:ℝ))^(k*j) := by
  let L := family m j ×ˢ family n v
  refine le_trans (chance_boole _ L (fun x B => verts B x.1 ⊆ x.2) ?_) ?_
  · rintro B ⟨S,hs,hb⟩
    obtain ⟨V,hV,_,he⟩ := exists_subsuperset_card_eq (subset_univ _) hb (by simpa using hv)
    exact ⟨(S,V),mem_product.mpr ⟨family_mem.mpr hs,family_mem.mpr he⟩,hV⟩
  have he (x) (hx : x ∈ L) :
      chance (systemLaw w q n m) (fun B => verts B x.1 ⊆ x.2) =
      (v / (n:ℝ))^(k*j) := by
    rw [within_labels,family_mem.mp (mem_product.mp hx).1,family_mem.mp (mem_product.mp hx).2]
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,card_product,family_count,family_count]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul (Nat.choose_le_pow m j) (Nat.choose_le_pow n v)) (by positivity)

theorem powers_cover (hk : 1 ≤ k) (j : ℕ) : (k-1)*j+j = k*j := by
  rw [Nat.sub_mul,Nat.one_mul,Nat.sub_add_cancel (by simpa using Nat.mul_le_mul_right j hk)]

theorem cycle_bound (w : Marks G F k) (q : Dist F) (m j : ℕ)
    (hk : 1 ≤ k) (hn : (k-1)*j ≤ n) :
    chance (systemLaw w q n m) (crowded j ((k-1)*j)) ≤
      (m / (n:ℝ))^j * (((k-1)*j:ℕ):ℝ)^(k*j) := by
  refine (crowded_bound w q m j hn).trans_eq ?_
  have h : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [div_pow,div_pow,← powers_cover hk j,pow_add (n:ℝ)]
  field_simp

theorem large_bound (w : Marks G F k) (q : Dist F) (m l : ℕ) (hl : 1 ≤ l)
    (hk : 1 ≤ k) (hn : treeSize k (l+1) ≤ n) :
    chance (systemLaw w q n m) (crowded (l+1) (treeSize k (l+1))) ≤
      (m / (n:ℝ)) * ((m:ℝ)^l / (n:ℝ)^(l-1)) *
        (treeSize k (l+1):ℝ)^(k*(l+1)) := by
  refine (crowded_bound w q m (l+1) hn).trans_eq ?_
  have h : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have ht : treeSize k (l+1) + l = k*(l+1) := by
    have := powers_cover hk (l+1)
    unfold treeSize
    omega
  rw [div_pow,← ht,pow_add (n:ℝ),pow_succ (m:ℝ),show (n:ℝ)^l = n^(l-1)*(n:ℝ) by
    rw [← pow_succ,Nat.sub_add_cancel hl]]
  field_simp

end
end ModuleSAT

