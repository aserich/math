module
public import ModuleSAT.Labels

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F : Type} [AddCommGroup G] [AddCommGroup F] [Fintype G] [Fintype F]
  {k : ℕ} {p : Dist (G →+ F)} {q : Dist F} {w : Marks G F k} {n m h l j v : ℕ}
  {A B C : Instance G F k n m} {S T R : Finset (Fin m)} {r : Fin m}
  {J L : Finset (Finset (Fin m))} {V : Finset (Fin n)} {a b t u ε δ : ℝ}
  {f : Fin v → Fin n} {D : Instance G F k v m}

theorem chance_cells {X I : Type} [Fintype X] (p : Dist X) {F : X → Prop}
    (J : Finset I) (f : X → I) (h : ∀ i, F i → f i ∈ J) :
    chance p F = ∑ j ∈ J, chance p (fun x => F x ∧ f x = j) := by
  simp only [chance,← p.sum J (fun x j => mask (F x ∧ f x = j))]
  apply p.eq
  intro i
  by_cases hi : F i
  · rw [sum_eq_single_of_mem (f i) (h i hi),keep hi,keep (And.intro hi rfl)]
    exact fun j _ hj => drop fun hh => hj hh.2.symm
  simp [mask,hi]

instance (k l : ℕ) : NeZero (treeSize k l) := ⟨Nat.succ_ne_zero _⟩

omit [Fintype G] [Fintype F] in
theorem pattern_all (h : pattern D univ) (hv : v = treeSize k m) :
    verts D univ = univ := by
  apply eq_of_subset_of_card_le (subset_univ _)
  rw [h.2,card_univ,card_univ,Fintype.card_fin,Fintype.card_fin,hv]

def templateMass (w : Marks G F k) (q : Dist F) (l : ℕ) :=
  (treeSize k l : ℝ)^(k*l) * hitRate w q (treeSize k l) l

variable [NeZero n]

theorem labeled_mass (w : Marks G F k) (q : Dist F)
    (hv : V.card = treeSize k m) :
    chance (systemLaw w q n m) (fun B => pattern B univ ∧ verts B univ = V) =
      templateMass w q m / (n:ℝ)^(k*m) := by
  obtain ⟨f,hf,rfl⟩ := number_set hv
  let v := treeSize k m
  have hh (D : Instance G F k v m) :
      (pattern (label f D) univ ∧ verts (label f D) univ = univ.image f) ↔ pattern D univ := by
    rw [label_pattern hf,label_verts]
    exact ⟨And.left,fun h => ⟨h,by rw [pattern_all h rfl]⟩⟩
  rw [templateMass,hitRate,mul_comm,mul_div_assoc,← div_pow,chance,chance,Dist.E,Dist.E,
      Finset.sum_mul]
  symm
  apply Fintype.sum_of_injective (label f) (label_inj hf)
  · intro B hb
    rw [drop (fun h => hb (label_range h.2)),mul_zero]
  intro D
  rw [hh,label_weight]
  ring

theorem hit_rate (w : Marks G F k) (q : Dist F) (m : ℕ) :
    hitRate w q n m = n.choose (treeSize k m) *
      (templateMass w q m / (n:ℝ)^(k*m)) := by
  let J := powersetCard (treeSize k m) (univ : Finset (Fin n))
  have hh (B : Instance G F k n m) (hb : pattern B univ) : verts B univ ∈ J :=
    mem_powersetCard.mpr ⟨subset_univ _,by simpa using hb.2⟩
  rw [hitRate,chance_cells _ J _ hh,sum_congr rfl (fun V hV => labeled_mass w q
    (mem_powersetCard.mp hV).2),sum_const,nsmul_eq_mul,card_powersetCard,card_univ,Fintype.card_fin]

theorem lawful_iff : 0 < systemLaw (iid p k) q n m B ↔ lawful p q B univ := by
  rw [systemLaw,iid_positive]
  simp only [lawful,mem_univ,forall_const]
  apply forall_congr'
  intro r
  simp only [equations,rowLaw,Dist.prod_apply]
  have hi : 0 < iid (uni n) k (B r).1.2 :=
    by rw [iid_positive];intro i;rw [uniform_at];exact div_pos one_pos (by exact_mod_cast NeZero.pos n)
  have ha := (iid p k).nn (B r).1.1
  have hb := q.nn (B r).2
  constructor
  · intro h
    exact ⟨ha.lt_of_ne (by intro he;rw [← he,zero_mul,zero_mul] at h;exact (lt_irrefl _ h)),
      hb.lt_of_ne (by intro he;rw [← he,mul_zero] at h;exact (lt_irrefl _ h))⟩
  exact fun h => mul_pos (mul_pos h.1 hi) h.2

omit [NeZero n] in
theorem First.mass (h : First p q k l) (hk : 2 ≤ k) :
    0 < templateMass (iid p k) q l := by
  obtain ⟨B,hb,_,hh⟩ := h.witness hk
  exact mul_pos (pow_pos (by exact_mod_cast NeZero.pos (treeSize k l)) _)
    (chance_pos.mpr ⟨B,lawful_iff.mpr hb,hh⟩)

end
end ModuleSAT

