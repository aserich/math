import PoolCeiling
open Real Finset Filter Topology
open scoped Classical symmDiff
noncomputable section
namespace Codes.Pools
variable {n : ℕ}


abbrev Vertex (n : ℕ) := Fin n ⊕ Fin n
def edge (e : Wiring n) (u v : Vertex n) : Prop :=
  ∃ i : Sockets n, u = .inl i.1 ∧ v = .inr (e i).1
abbrev Component (e : Wiring n) := Quotient (Relation.EqvGen.setoid (edge e))
def part (e : Wiring n) : Vertex n → Component e :=
  Quotient.mk (Relation.EqvGen.setoid (edge e))

local instance componentsFinite (e : Wiring n) : Fintype (Component e) :=
  Fintype.ofSurjective (part e) Quotient.mk_surjective

def components (e : Wiring n) := Fintype.card (Component e)

def read (z : Labels n) (u : Vertex n) : Bool :=
  Sum.elim (fun i => decide (i ∈ z.1)) (fun i => decide (i ∈ z.2)) u

def labelsOf (f : Vertex n → Bool) : Labels n :=
  (univ.filter fun i => f (.inl i), univ.filter fun i => f (.inr i))

theorem read_labels (f : Vertex n → Bool) (x) : read (labelsOf f) x = f x := by
  cases x <;> simp [read,labelsOf]

theorem labels_read (z : Labels n) : labelsOf (read z) = z := by
  ext <;> simp [labelsOf,read]

def closed (e : Wiring n) (z : Labels n) : Prop :=
  (ports z.1).map e.toEmbedding = ports z.2

theorem closed_iff (e : Wiring n) (z : Labels n) :
    closed e z ↔ ∀ u v, edge e u v → read z u = read z v := by
  have he (y : Sockets n) :
      e y ∈ (ports z.1).map e.toEmbedding ↔ y.1 ∈ z.1 := by
    change e.toEmbedding y ∈ (ports z.1).map e.toEmbedding ↔ _
    simp [ports]
  rw [closed,Finset.ext_iff,e.surjective.forall]
  simp only [he]
  simp only [ports,mem_product,mem_univ,and_true]
  constructor
  · rintro h _ _ ⟨i,rfl,rfl⟩
    simp [read,h i]
  · intro h i
    simpa [read] using h _ _ ⟨i,rfl,rfl⟩

theorem constant_on (e : Wiring n) (z : Labels n) (hz : closed e z) (u v : Vertex n)
    (huv : Relation.EqvGen (edge e) u v) : read z u = read z v := by
  induction huv with
  | rel a b h => exact (closed_iff e z).mp hz a b h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ha hb => exact ha.trans hb

/-- Each component contributes one independent bit to the homogeneous fibre. -/
def assignments (e : Wiring n) : {z : Labels n // closed e z} ≃ (Component e → Bool) where
  toFun z := Quotient.lift (read z.val) (constant_on e z.val z.property)
  invFun f := ⟨labelsOf (f ∘ part e), (closed_iff e _).mpr (by
    intro u v huv
    rw [read_labels,read_labels]
    exact congrArg f (Quotient.sound (Relation.EqvGen.rel _ _ huv)))⟩
  left_inv z := Subtype.ext (labels_read z.val)
  right_inv f := by
    funext c
    obtain ⟨u,rfl⟩ := (show Function.Surjective (part e) from Quotient.mk_surjective) c
    exact read_labels _ u

theorem count_components (e : Wiring n) : count e = (2:ℝ)^components e := by
  have hc := Fintype.card_congr (assignments e)
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_subtype] at hc
  have h (z : Labels n) : hit (ports z.1) (ports z.2) e =
      if closed e z then 1 else 0 := by
    by_cases hz : (ports z.1).map e.toEmbedding = ports z.2 <;> simp [hit,closed,hz]
  simp only [count,h]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,hc]
  simp [components]

def conditionalBits (e : Wiring n) :=
  OnePool.conditionalEntropy (Selection.Dist.uniform (Labels n))
    (fun z => Selection.atom (parity e z)) / log 2

theorem components_exact (e : Wiring n) : conditionalBits e = components e := by
  rw [conditionalBits,uniform_fibre,div_eq_iff (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne',
    ← (Selection.Dist.uniform (Labels n)).const ((components e:ℝ) * log 2)]
  apply Selection.Dist.eq
  intro z
  rw [← Real.log_pow,← count_components,← fibre_size e z]
  congr 3
  ext
  simp [fibre]
end Codes.Pools
