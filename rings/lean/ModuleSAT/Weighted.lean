module
public import ModuleSAT.Equations

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

theorem Dist.floor_mass {X : Type} [Fintype X] (p : Dist X) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, 0 < p x → c ≤ p x := by
  classical
  obtain ⟨i,hi⟩ := p.positive
  obtain ⟨j,hj,he⟩ := exists_min_image (univ.filter fun i => 0 < p i) (fun i => p i)
    ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  exact ⟨_,(mem_filter.mp hj).2,fun x hx => he _ (mem_filter.mpr ⟨mem_univ _,hx⟩)⟩

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Fintype G] [Fintype F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}
  {M N D R : ℕ → ℕ} {u' v' : ℕ → ℝ}
  {f g : Law G → ℝ}
  {H J : AddSubgroup F}
  {p : Dist (G →+ F)} {K : AddSubgroup G} {α β : G →+ F}
  {Y : G → AddSubgroup F}
  {q : Dist F} {Z : Batch G F k n m}

variable [NeZero n]

theorem row_block {E : Equation G F k n → Prop} (w : Marks G F k) (q : Dist F)
    (a : Mark G F k) (b : F) (T : Finset (Fin n))
    (h : ∀ v, (∀ i, v i ∈ T) → E ((a,v),b)) :
    w a * ((T.card / (n:ℝ))^k * q b) ≤ chance (equations w q n) E := by
  rw [chance,equations,rowLaw,Dist.prod_E,Dist.prod_E]
  refine le_trans ?_ (w.term (fun _ => Dist.nonneg _ fun _ =>
    q.nonneg fun _ => mask_nn _) a)
  apply mul_le_mul_of_nonneg_left _ (w.nn a)
  rw [← uniform_set,← iid_every]
  rw [chance,← Dist.right]
  apply Dist.mono
  intro v
  by_cases hv : ∀ i, v i ∈ T
  · rw [keep hv,one_mul]
    exact chance_of (F := fun u => E ((a,v),u)) (h v hv)
  rw [drop hv,zero_mul]
  exact q.nonneg fun _ => mask_nn _

def sites (L : Kernel G n) (K : AddSubgroup G) : Finset (Fin n) := by
  classical
  exact univ.filter (fun i => proj L i = K)

theorem site_ratio (L : Kernel G n) (K : AddSubgroup G) :
    empirical L K = (sites L K).card / (n:ℝ) := by
  classical
  rw [← Dist.test,empirical,Dist.image_E,← uniform_set]
  simp [chance,sites]

def record (v : Fin d → Fin n) : Config G n →+ Config G d where
  toFun x i := x (v i)
  map_zero' := rfl
  map_add' _ _ := rfl

omit [NeZero n] [Fintype F] [Fintype G] in
theorem pinned_sites (Z : Batch G F k n m) (v : Fin d → Fin n) (K : AddSubgroup G) :
    SmallOn (mat Z) (record v) K (sites (homogeneous Z ⊓ hold G v) K) := by
  classical
  intro x hx hv i hi
  rw [← (mem_filter.mp hi).2]
  exact proj_mem _ ⟨AddMonoidHom.mem_ker.mpr hx,mem_hold.mpr fun j => congrFun hv j⟩

def consistent (Z : Batch G F k n m) (b : Config F m) (v : Fin d → Fin n)
    (u : Config G d) (r : Equation G F k n) :=
  ∃ x, mat Z x = b ∧ record v x = u ∧ satisfies x r

omit [NeZero n] in
theorem excluded_mark (hK : hostile p (targets p q k) K)
    (Z : Batch G F k n m) (b : Config F m) (v : Fin d → Fin n) (u : Config G d) :
    ∃ (T : Finset (Fin n)) (a : Mark G F k) (y : F),
      0 < iid p k a ∧ 0 < q y ∧
      (sites (homogeneous Z ⊓ hold G v) K).card ≤ Fintype.card G * T.card ∧
      ∀ l, (∀ i, l i ∈ T) → ¬consistent Z b v u ((a,l),y) := by
  obtain ⟨J,hc,hm⟩ := hK
  let W := {r : Mark G F k × F // 0 < iid p k r.1 ∧ 0 < q r.2}
  have hx (z : G) : ∃ r : W, r.val.2 - ∑ j, r.val.1 j z ∉ J := by
    have hh := mt targets_le.mpr (hm z)
    push Not at hh
    obtain ⟨a,ha,y,hy,he⟩ := hh
    exact ⟨⟨(a,y),ha,hy⟩,he⟩
  obtain ⟨T,r,hT,hr⟩ := obstruct_volume (pinned_sites Z v K) (fun r : W => r.val.1)
    (fun r => r.val.2) (fun r i => hc _ (iid_positive.mp r.property.1 i)) hx b u
  exact ⟨T,r.val.1,r.val.2,r.property.1,r.property.2,hT,
    by rintro l hl ⟨x,hx,hv,he⟩;exact hr l hl x hx hv he⟩

end
end ModuleSAT

