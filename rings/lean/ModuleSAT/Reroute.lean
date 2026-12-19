module
public import ModuleSAT.Debt

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Finite G] [Finite F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}
  {L M : Kernel G n} {P Q : Ensemble G n} {R : Row G F k n} {v : Fin k → Fin n} {p : Fin n} {u : List (AddSubgroup G)}
  {K K' : Kernel G (n+1)} {A A' : Ensemble G (n+1)}

def blank (k : ℕ) : Config Bool k := fun _ => false
def tick (i : Fin k) : Config Bool k := fun j => decide (j = i)

/-- A true bit routes the corresponding slot to vertex zero. -/
def route (r : Row G F k n) (z : Config Bool k) : Row G F k (n+1) :=
  (r.1,fun i => if z i then 0 else (r.2 i).succ)

def nextK (K : Kernel G (n+1)) (r : Row G F k n) (z : Config Bool k) :=
  K ⊓ (lin (route r z)).ker

def trim (a : Mark G F k) (i : Fin k) := Function.update a i 0

section
omit [Finite G] [Finite F]

theorem route_blank (r : Row G F k n) :
    (lin (route r (blank k))).ker = widen (lin r).ker := by
  ext x
  simp [route,widen,AddSubgroup.mem_comap,lin,blank]

theorem next_bound (K : Kernel G (n+1)) (r : Row G F k n) (z : Config Bool k) :
    frozen K ⊓ hold G r.2 ≤ down (nextK K r z) := by
  rintro x ⟨hx,he⟩
  have hh (i : Fin k) : zeroMap x ((route r z).2 i) = 0 := by
    simp only [route]
    split <;> simp [mem_hold.mp he]
  exact AddSubgroup.mem_map.mpr ⟨zeroMap x,⟨hx,AddMonoidHom.mem_ker.mpr
    (by simp only [lin,AddMonoidHom.coe_mk,ZeroHom.coe_mk,hh,map_zero,sum_const_zero])⟩,tail_zero x⟩

theorem reach_trim (a : Mark G F k) (U : Fin k → AddSubgroup G) (i : Fin k) :
    reach (trim a i) U = omitAt a U i := by
  unfold reach omitAt
  apply iSup_congr
  intro j
  by_cases h : j = i
  · subst j; simp [trim]
  simp [trim,h]

theorem route_tick (r : Row G F k n) (i : Fin k) (x : Config G (n+1)) :
    lin (route r (tick i)) x = r.1 i (x 0) + lin (trim r.1 i,r.2) (tailMap x) := by
  have he (j : Fin k) :
      (route r (tick i)).1 j (x ((route r (tick i)).2 j)) =
        (if j = i then r.1 i (x 0) else 0) + trim r.1 i j (tailMap x (r.2 j)) := by
    by_cases h : j = i <;> simp [route,tick,h,trim]
  change (∑ j, (route r (tick i)).1 j (x ((route r (tick i)).2 j))) = _
  simp only [he,sum_add_distrib]
  rw [Finset.sum_ite_eq',ite_eq_left (mem_univ i)]
  rfl

theorem frozen_rule (K : Kernel G (n+1)) {f : Config G (n+1) →+ F}
    {a : Mark G F k} {b : G →+ F} {v : Fin k → Fin n}
    (h : ∀ x, f x = b (x 0) + lin (a,v) (tailMap x)) :
    frozen (K ⊓ f.ker) = frozen K ⊓ (lin (a,v)).ker := by
  ext x
  simp [frozen,AddSubgroup.mem_comap,h]

theorem root_rule {f : Config G (n+1) →+ F} {a : Mark G F k}
    {b : G →+ F} (h : ∀ x, f x = b (x 0) + lin (a,v) (tailMap x)) (hp : Perfect K v) :
    root (K ⊓ f.ker) = root K ⊓ (reach a (proj (down K) ∘ v)).comap b := by
  have he (x : Config G (n+1)) (hx : x ∈ K) :
      lin (a,v) (tailMap x) ∈ reach a (proj (down K) ∘ v) :=
    lin_le (down K) (a,v) (AddSubgroup.mem_map.mpr
      ⟨_,AddSubgroup.mem_map.mpr ⟨x,hx,rfl⟩,rfl⟩)
  ext z
  constructor
  · intro hz
    obtain ⟨x,⟨hx,hk⟩,rfl⟩ := AddSubgroup.mem_map.mp hz
    refine ⟨proj_mem _ hx,?_⟩
    change b (x 0) ∈ reach a (proj (down K) ∘ v)
    change f x = 0 at hk
    rw [h,add_eq_zero_iff_eq_neg] at hk
    rw [hk]
    exact AddSubgroup.neg_mem _ (he x hx)
  rintro ⟨hz,hb⟩
  obtain ⟨x,hx,rfl⟩ := AddSubgroup.mem_map.mp hz
  change b (x 0) ∈ reach a (proj (down K) ∘ v) at hb
  have ht := AddSubgroup.add_mem _ hb (he x hx)
  rw [← h,← hp.image] at ht
  obtain ⟨y,hy,hy'⟩ := AddSubgroup.mem_map.mp ht
  refine AddSubgroup.mem_map.mpr ⟨x - zeroMap y,⟨K.sub_mem hx hy,?_⟩,by simp [coord]⟩
  change f (x - zeroMap y) = 0
  rw [map_sub,h (zeroMap y),zeroMap_first,map_zero,zero_add,tail_zero,hy',
    sub_self]

theorem root_blank (h : Perfect K R.2) :
    root (nextK K R (blank k)) = root K := by
  have he (x : Config G (n+1)) :
      lin (route R (blank k)) x = (0 : G →+ F) (x 0) + lin (R.1,R.2) (tailMap x) := by
    simp [lin,route,blank]
  rw [nextK,root_rule he h,inf_eq_left.mpr]
  intro x _
  simp [AddSubgroup.mem_comap]

theorem root_tick (h : Perfect K R.2) (i : Fin k) :
    root (nextK K R (tick i)) = root K ⊓ msg R.1 (proj (down K) ∘ R.2) i := by
  rw [nextK,root_rule (route_tick R i) h,reach_trim]
  rfl

end


omit [Finite F] in
theorem next_frozen (K : Kernel G (n+1)) (r : Row G F k n) (z : Config Bool k) :
    hsize (frozen K) - hsize (frozen (nextK K r z)) =
      hsize ((frozen K).map ((lin (route r z)).comp zeroMap)) := by
  rw [image_cost,cost]
  have he : frozen (nextK K r z) =
      frozen K ⊓ ((lin (route r z)).comp zeroMap).ker := by
    ext x
    simp [frozen,nextK,AddSubgroup.mem_comap]
  rw [he]

theorem next_frozen_bounds (K : Kernel G (n+1)) (r : Row G F k n) (z : Config Bool k) :
    hsize (frozen K) - hsize (frozen (nextK K r z)) ∈ Set.Icc (0:ℝ) (log (Nat.card F)) := by
  rw [next_frozen]
  exact ⟨hsize_nonneg _, (hsize_mono le_top).trans_eq hsize_top⟩

omit [Finite F] in
theorem frozen_change (h : Perfect K R.2) (i : Fin k) :
    hsize (frozen (nextK K R (tick i))) - hsize (frozen (nextK K R (blank k))) =
      hsize (reach R.1 (proj (down K) ∘ R.2)) - hsize (omitAt R.1 (proj (down K) ∘ R.2) i) := by
  rw [nextK,nextK,frozen_rule _ (route_tick R i),route_blank,frozen_cut]
  have he := image_cost (frozen K) (lin R)
  have he' := image_cost (frozen K) (lin (trim R.1 i,R.2))
  rw [show R = (R.1,R.2) from rfl, h.image,cost] at he
  rw [h.image,reach_trim,cost] at he'
  linarith

end
end ModuleSAT

