module
public import ModuleSAT.Extend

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

def readout (G : Type) [AddCommGroup G] (v : Fin k → Fin n) : Config G n →+ Config G k where
  toFun x := x ∘ v
  map_zero' := rfl
  map_add' _ _ := rfl

def Perfect (K : Kernel G (n+1)) (v : Fin k → Fin n) :=
  (frozen K).map (readout G v) = rectangle (proj (down K) ∘ v)

def shortfall (K : Kernel G (n+1)) (v : Fin k → Fin n) :=
  (∑ i, hsize (proj (down K) (v i))) - cost (frozen K) (hold G v)

section
omit [Finite G] [Finite F]

theorem readout_ker (G : Type) [AddCommGroup G] (v : Fin k → Fin n) :
    (readout G v).ker = hold G v := by
  ext x
  simp only [AddMonoidHom.mem_ker,mem_hold,funext_iff]
  rfl

theorem readout_le (K : Kernel G (n+1)) (v : Fin k → Fin n) :
    (frozen K).map (readout G v) ≤ rectangle (proj (down K) ∘ v) := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := AddSubgroup.mem_map.mp hy
  exact mem_rectangle.mpr fun i => proj_mem (v i) (frozen_le K hx)

theorem rectangle_lin (a : Mark G F k) (U : Fin k → AddSubgroup G) :
    (rectangle U).map (lin (a,id)) = reach a U := by
  apply le_antisymm
  · have hh : proj (rectangle U) = U := funext (rectangle_proj U)
    simpa only [hh,Function.comp_id] using lin_le (rectangle U) (a,id)
  apply iSup_le
  intro i y hy
  obtain ⟨x,hx,rfl⟩ := AddSubgroup.mem_map.mp hy
  refine AddSubgroup.mem_map.mpr ⟨Pi.single i x,mem_rectangle.mpr ?_,?_⟩
  · intro j
    by_cases h : j = i
    · subst j; simpa
    simp [Pi.single_eq_of_ne h]
  change ∑ j, a j ((Pi.single i x : Fin k → G) j) = a i x
  rw [Fintype.sum_eq_single i (fun j hj => by simp [Pi.single_eq_of_ne hj])]
  simp

theorem readout_lin (v : Fin k → Fin n) (a : Mark G F k) :
    lin (a,v) = (lin (a,id)).comp (readout G v) := rfl

theorem Perfect.image (h : Perfect K v) (a : Mark G F k) :
    (frozen K).map (lin (a,v)) = reach a (proj (down K) ∘ v) := by
  rw [readout_lin,← AddSubgroup.map_map,h,rectangle_lin]

theorem Perfect.ordinary (h : Perfect (widen L) v) (a : Mark G F k) :
    L.map (lin (a,v)) = reach a (proj L ∘ v) := by
  simpa only [frozen_widen,down_widen] using h.image a

end

theorem shortfall_eq (K : Kernel G (n+1)) (v : Fin k → Fin n) :
    shortfall K v = hsize (rectangle (proj (down K) ∘ v)) -
      hsize ((frozen K).map (readout G v)) := by
  rw [rectangle_size,image_cost,readout_ker]
  rfl

theorem shortfall_nn (K : Kernel G (n+1)) (v : Fin k → Fin n) : 0 ≤ shortfall K v := by
  rw [shortfall_eq]
  exact sub_nonneg.mpr (hsize_mono (readout_le K v))

theorem shortfall_gap (K : Kernel G (n+1)) (v : Fin k → Fin n) :
    mask (¬ Perfect K v) * log 2 ≤ shortfall K v := by
  by_cases h : Perfect K v
  · rw [drop (not_not.mpr h),zero_mul]
    exact shortfall_nn _ _
  rw [keep h,one_mul,shortfall_eq]
  exact hsize_gap ((readout_le K v).lt_of_ne h)

end
end ModuleSAT

