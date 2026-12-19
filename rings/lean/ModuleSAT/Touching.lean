module
public import ModuleSAT.Template

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F : Type} [AddCommGroup G] [AddCommGroup F] [Fintype G] [Fintype F]
  {k : ℕ} {p : Dist (G →+ F)} {q : Dist F} {w : Marks G F k} {n m h l j v : ℕ}
  {A B C : Instance G F k n m} {S T R : Finset (Fin m)} {r : Fin m}
  {J L : Finset (Finset (Fin m))} {V : Finset (Fin n)} {a b t u ε δ : ℝ}

def touches (B : Instance G F k n m) (S : Finset (Fin m)) :=
  ∃ r ∉ S, ∃ i, slots B r i ∈ verts B S

omit [Fintype F] [Fintype G] in
theorem pattern.cross (h : pattern B T) (hne : S ≠ T) (hc : S.card = T.card)
    (hi : ¬Disjoint S T) : touches B S := by
  have he : T ∩ S ⊂ T := by
    refine ⟨inter_subset_left,fun hh => hne (eq_of_subset_of_card_le ?_ hc.le).symm⟩
    exact hh.trans inter_subset_right
  obtain ⟨r,hr,hn,v,hv⟩ := h.1.crossing he (by
    obtain ⟨i,hs,ht⟩ := not_disjoint_iff.mp hi
    exact ⟨i,mem_inter.mpr ⟨ht,hs⟩⟩)
  obtain ⟨j,rfl⟩ := mem_ends.mp (mem_inter.mp hv).1
  exact ⟨r,fun hs => hn (mem_inter.mpr ⟨hr,hs⟩),j,verts_mono B inter_subset_right
    (mem_inter.mp hv).2⟩

variable [NeZero n]

theorem slot_hit (w : Marks G F k) (q : Dist F) (i : Fin k) (V : Finset (Fin n)) :
    chance (equations w q n) (fun x => x.1.2 i ∈ V) = V.card / (n:ℝ) := by
  rw [← uniform_set V,← chance_iid (uni n) k i]
  simp [chance,equations,rowLaw,Dist.prod_E]

theorem outside_hit (w : Marks G F k) (q : Dist F) (hc : S.card = l)
    (r : Fin m) (i : Fin k) :
    chance (systemLaw w q n m)
      (fun B => pattern B S ∧ r ∉ S ∧ slots B r i ∈ verts B S) ≤
    hitRate w q n l * (treeSize k l / (n:ℝ)) := by
  rw [← pattern_chance w q hc,chance,chance,← Dist.right]
  unfold systemLaw
  rw [iid_refresh _ r]
  apply Dist.mono
  intro B
  by_cases hr : r ∈ S
  · simp only [hr,not_true,false_and,and_false,drop (id : ¬False),Dist.const]
    exact mul_nonneg (mask_nn _) (by positivity)
  have he (x : Equation G F k n) (s) (hs : s ∈ S) : Function.update B r x s = B s :=
    Function.update_of_ne (show s ≠ r from fun h => hr (h ▸ hs)) _ _
  have hv (x : Equation G F k n) : verts (Function.update B r x) S = verts B S :=
    verts_eq fun e he' => by rw [slots,slots,he x e he']
  have hh (x : Equation G F k n) :
      mask (pattern (Function.update B r x) S ∧ r ∉ S ∧
        slots (Function.update B r x) r i ∈ verts (Function.update B r x) S) =
      mask (pattern B S) * mask (x.1.2 i ∈ verts B S) := by
    simp only [pattern_local (he x),hr,not_false_eq_true,true_and,hv,slots,
      Function.update_self,mask_and]
  rw [Dist.eq _ hh,Dist.left,← chance,slot_hit]
  by_cases hp : pattern B S
  · rw [hp.2,hc]
  simp [drop hp]

theorem outside_count (w : Marks G F k) (q : Dist F) (hc : S.card = l) :
    chance (systemLaw w q n m) (fun B => pattern B S ∧ touches B S) ≤
      hitRate w q n l * ((m:ℝ)*k*treeSize k l / n) := by
  refine le_trans (chance_boole _ (univ : Finset (Fin m × Fin k)) (fun e B =>
    pattern B S ∧ e.1 ∉ S ∧ slots B e.1 e.2 ∈ verts B S) ?_) ?_
  · rintro B ⟨hp,r,hr,i,hi⟩
    exact ⟨(r,i),mem_univ _,hp,hr,hi⟩
  refine (sum_le_card_nsmul _ _ _ (fun j _ => outside_hit w q hc j.1 j.2)).trans_eq ?_
  rw [nsmul_eq_mul,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.cast_mul]
  ring

end
end ModuleSAT

