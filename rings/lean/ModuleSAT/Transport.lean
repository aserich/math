module
public import ModuleSAT.Encoding

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Finite G] [Finite F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}
  {M N D R : ℕ → ℕ} {u' v' : ℕ → ℝ}
  {f g : Law G → ℝ}
  {H J : AddSubgroup F}
  {p : Dist (G →+ F)} {K : AddSubgroup G} {α β : G →+ F}
  {Z : Batch G F k n m} {u₀ : G →+ V} {v₀ : F →+ V}
  {T₀ : Mark G F k → (F →+ V)} {b₀ : Mark G F k → Mark V V k}

/-- A deterministic map of systems, allowed to depend on the whole
    list of coefficients of the row. -/
structure Translates (w : Marks G F k) (H : AddSubgroup F) (u₀ : G →+ V) (v₀ : F →+ V)
    (T₀ : Mark G F k → (F →+ V)) (b₀ : Mark G F k → Mark V V k) : Prop where
  iso : ∀ a, 0 < w a → ∀ i, Function.Bijective (b₀ a i)
  input : ∀ a, 0 < w a → ∀ i x, T₀ a (a i x) = b₀ a i (u₀ x)
  output : ∀ a, 0 < w a → ∀ y ∈ H, T₀ a y = v₀ y

def recode (b₀ : Mark G F k → Mark V V k) (r : Row G F k n) : Row V V k n := (b₀ r.1,r.2)

def outVec (T₀ : Mark G F k → (F →+ V)) (Z : Batch G F k n m) :
    Config F m →+ Config V m where
  toFun x e := T₀ (Z e).1 (x e)
  map_zero' := by ext;simp
  map_add' _ _ := by ext;simp

omit [Finite V] in
theorem Translates.range (hc : Translates w H u₀ v₀ T₀ b₀) (h : ∀ e, 0 < w (Z e).1) :
    (mat Z).range ≤ (mat (recode b₀ ∘ Z)).range.comap (outVec T₀ Z) := by
  intro y hy
  obtain ⟨x,rfl⟩ := AddMonoidHom.mem_range.mp hy
  refine AddMonoidHom.mem_range.mpr ⟨u₀ ∘ x,?_⟩
  funext e
  change (∑ i, b₀ (Z e).1 i (u₀ (x ((Z e).2 i)))) =
    T₀ (Z e).1 (∑ i, (Z e).1 i (x ((Z e).2 i)))
  rw [map_sum]
  exact sum_congr rfl fun i _ => (hc.input _ (h e) i _).symm

omit [Finite V] in
theorem Translates.cover (hc : Translates w H u₀ v₀ T₀ b₀) (h : ∀ e, 0 < w (Z e).1) :
    box (Fin m) (H.map v₀) ≤ (box (Fin m) H).map (outVec T₀ Z) := by
  intro y hy
  choose x hx he using fun e => AddSubgroup.mem_map.mp (mem_box.mp hy e)
  exact AddSubgroup.mem_map.mpr ⟨x,mem_box.mpr hx,
    funext fun e => (hc.output _ (h e) _ (hx e)).trans (he e)⟩

theorem Translates.cost (hc : Translates w H u₀ v₀ T₀ b₀) (h : ∀ e, 0 < w (Z e).1) :
    deficit (H.map v₀) (recode b₀ ∘ Z) ≤ deficit H Z := by
  rw [deficit_cost,deficit_cost]
  refine (cost_mono (hc.cover h) _).trans ?_
  rw [← sup_cost,slice_cost]
  exact cost_anti _ (hc.range h)

theorem sample_recode (b₀ : Mark G F k → Mark V V k) (w : Marks G F k)
    (n : ℕ) [NeZero n] : (rowLaw w n).image (recode b₀) = rowLaw (w.image b₀) n := by
  apply Dist.ext_E
  intro f
  simp only [rowLaw,Dist.image_E,Dist.prod_E];rfl

theorem Translates.lower (hc : Translates w H u₀ v₀ T₀ b₀) (hk : 2 ≤ k) (ht : 0 ≤ t) :
    hsize (H.map v₀) * xorLoss k t ≤ pressure w H t := by
  have he : Isos (w.image b₀) := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := image_pos.mp hb
    exact hc.iso a ha
  refine (he.lower hk ht _).trans ?_
  apply le_of_tendsto_of_tendsto (deficit_mean _ _ (count_density ht))
    (deficit_mean _ _ (count_density ht))
  refine Eventually.of_forall fun n => div_le_div_of_nonneg_right ?_ (by positivity)
  rw [draws,draws,← sample_recode,← iid_map]
  apply on_pos
  intro Z hZ
  apply hc.cost
  intro e
  have hu := iid_positive.mp hZ e
  rw [rowLaw,Dist.prod_apply] at hu
  exact pos_of_mul_pos_left hu (Dist.nn _ _)

end
end ModuleSAT

