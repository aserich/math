module
public import ModuleSAT.Injection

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
  {A : AddSubgroup G}

def rowImage (A : AddSubgroup G) (a : Mark G F k) := reach a (fun _ => A)

/-- All k slots are injective after dividing inputs by A and outputs
    by the sum of the k images of A in that particular row. -/
def Reflects (p : Dist (G →+ F)) (k : ℕ) (A : AddSubgroup G) :=
  ∀ a, 0 < iid p k a → ∀ i, (rowImage A a).comap (a i) = A

omit [Finite G] [Finite F] in
theorem map_in_row (A : AddSubgroup G) (a : Mark G F k) (i : Fin k) :
    A.map (a i) ≤ rowImage A a := le_iSup (fun j => A.map (a j)) i

theorem Reflects.cross (hr : Reflects p k A) (hk : 2 ≤ k)
    (ha : 0 < p α) (hb : 0 < p β) : (A.map β).comap α ≤ A := by
  let i : Fin k := ⟨0,by omega⟩
  let j : Fin k := ⟨1,by omega⟩
  have hn : i ≠ j := by simp [i,j]
  let a := fun l => if l = j then β else α
  have hu : 0 < iid p k a := iid_positive.mpr fun l => by dsimp [a];split <;> assumption
  have he := (AddSubgroup.comap_mono (f := a i) (map_in_row A a j)).trans_eq (hr a hu i)
  simpa only [a,ite_eq_left rfl,ite_eq_right hn] using he

theorem Reflects.inter (hr : Reflects p k A) (hk : 2 ≤ k)
    (hK : Common p K J) (ha : 0 < p α) (hb : 0 < p β) :
    (K ⊓ A).map α = J ⊓ A.map β := by
  have hh : J ⊓ A.map β ≤ (K ⊓ A).map α := by
    rintro y ⟨hy,hz⟩
    rw [← hK α ha] at hy
    obtain ⟨x,hx,rfl⟩ := AddSubgroup.mem_map.mp hy
    exact AddSubgroup.mem_map.mpr ⟨x,⟨hx,hr.cross hk ha hb hz⟩,rfl⟩
  refine le_antisymm ?_ hh
  refine le_inf ((AddSubgroup.map_mono inf_le_left).trans_eq (hK α ha)) ?_
  intro y hy
  obtain ⟨x,hx,rfl⟩ := AddSubgroup.mem_map.mp hy
  have hm := (hK α ha).le (AddSubgroup.mem_map.mpr ⟨x,hx.1,rfl⟩)
  rw [← hK β hb] at hm
  obtain ⟨z,hz,he⟩ := AddSubgroup.mem_map.mp hm
  exact AddSubgroup.mem_map.mpr ⟨z,hr.cross hk hb ha
    (AddSubgroup.mem_map.mpr ⟨x,hx.2,he.symm⟩),he⟩

theorem Reflects.row_inter (hr : Reflects p k A) (hk : 2 ≤ k)
    (hK : Common p K J) (hh : H ≤ J) (hb : 0 < p β) (ha : 0 < iid p k a₁) :
    H ⊓ rowImage A a₁ = H ⊓ A.map β := by
  let i : Fin k := ⟨0,by omega⟩
  have hu := iid_positive.mp ha i
  have h₁ : H ⊓ rowImage A a₁ = H ⊓ (K ⊓ A).map (a₁ i) := by
    apply le_antisymm
    · refine le_inf inf_le_left ?_
      rintro y ⟨hy,hz⟩
      have hm := hh hy
      rw [← hK _ hu] at hm
      obtain ⟨x,hx,rfl⟩ := AddSubgroup.mem_map.mp hm
      exact AddSubgroup.mem_map.mpr ⟨x,⟨hx,(hr a₁ ha i).le hz⟩,rfl⟩
    exact inf_le_inf le_rfl ((AddSubgroup.map_mono inf_le_right).trans (map_in_row A a₁ i))
  rw [h₁,hr.inter hk hK hu hb,← inf_assoc,inf_eq_left.mpr hh]

theorem Reflects.detect (hr : Reflects p k A) (hk : 2 ≤ k)
    (hK : Common p K J) (hh : H ≤ J) (hb : 0 < p β) (ht : 0 ≤ t) :
    cost H (A.map β) * xorLoss k t ≤ pressure (iid p k) H t :=
  projection_lower _ A H _ (rowImage A) hr (fun _ => hr.row_inter hk hK hh hb) hk ht

end
end ModuleSAT

