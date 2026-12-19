module
public import ModuleSAT.DualRule

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F : Type} [AddCommGroup G] [AddCommGroup F] [Fintype G] [Fintype F]
  {p : Dist (G →+ F)} {q : Dist F} {N k n m h l j : ℕ} [NeZero N]
  {χ : F →+ ZMod N} {d e : G →+ ZMod N} {y z u : ZMod N}
  {a : Mark G F k} {b : F} {D : Fin k → G →+ ZMod N}
  {W : Fin k → ZMod N} {M : Fin k → ℕ} {i : Fin k}

def contradictionAt (p : Dist (G →+ F)) (q : Dist F) (k N m : ℕ) :=
  ∃ y ≠ 0, produces p q k N 0 y m

theorem dual_images {x : G} (hr : represented p q k N x)
    (hG : ∀ x : G, N • x = 0) (hF : ∀ b : F, N • b = 0)
    (hk : 0 < k) {α β} (hα : 0 < p α) (hβ : 0 < p β) :
    (annihilator (boundary p q k N)).map α ≤ (annihilator (boundary p q k N)).map β := by
  intro w hw
  obtain ⟨u,hu,rfl⟩ := AddSubgroup.mem_map.mp hw
  by_contra hn
  obtain ⟨χ,hχ,hne⟩ := separate hF hn
  let i : Fin k := ⟨0,hk⟩
  let a : Mark G F k := fun j => if j = i then α else β
  have ha : 0 < iid p k a := iid_positive.mpr fun j => by
    dsimp [a];split <;> assumption
  obtain ⟨b,hb⟩ := q.positive
  have hh := propagate hr hG ha hb χ i (by
    intro j hj v hv
    rw [show a j = β from ite_eq_right hj]
    exact hχ _ (AddSubgroup.mem_map.mpr ⟨v,hv,rfl⟩))
  exact hne (by simpa [a] using hh.1 u hu)

theorem dual_linear (hG : ∀ x : G, N • x = 0) (hF : ∀ b : F, N • b = 0)
    (hk : 0 < k) (h : ¬∃ m, contradictionAt p q k N m) :
    linearCase p q k := by
  have ht (y) (hy : ((0 : G →+ ZMod N),y) ∈ pairs p q k N) : y = 0 := by
    obtain ⟨m,hm⟩ := hy
    exact Classical.byContradiction fun hn => h ⟨m,y,hn,hm⟩
  obtain ⟨x,hx⟩ := graph_point hG ht
  let K := annihilator (boundary p q k N)
  obtain ⟨α,hα⟩ := p.positive
  have hc : Common p K (K.map α) := fun β hβ =>
    le_antisymm (dual_images hx hG hF hk hβ hα) (dual_images hx hG hF hk hα hβ)
  refine ⟨x,_,⟨K,hc⟩,targets_le.mpr ?_⟩
  intro a ha b hb
  by_contra hn
  obtain ⟨χ,hχ,hne⟩ := separate hF hn
  apply hne
  refine (propagate hx hG ha hb χ ⟨0,hk⟩ ?_).2
  intro j _ u hu
  apply hχ
  rw [← hc _ (iid_positive.mp ha j)]
  exact AddSubgroup.mem_map.mpr ⟨u,hu,rfl⟩

omit [NeZero N] in
theorem linear_dual {K : AddSubgroup G} {J : AddSubgroup F} {x : G}
    (hk : 2 ≤ k) (hc : Common p K J) (hx : targets p q k x ≤ J)
    (ht : TreeDP p q k N d y m h) :
    (∀ v ∈ K, d v = 0) ∧ d x = y := by
  induction ht with
  | start => simp
  | @link D W M h a b ha hb χ i _ he ih =>
    let j : Fin k := if i.val = 0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
    have hj : j ≠ i := by
      intro hj
      have hh := congrArg Fin.val hj
      unfold j at hh
      split at hh <;> simp only at hh <;> omega
    have hz (u) (hu : u ∈ J) : χ u = 0 := by
      rw [← hc _ (iid_positive.mp ha j)] at hu
      obtain ⟨v,hv,rfl⟩ := AddSubgroup.mem_map.mp hu
      have hh : D j v + χ (a j v) = 0 := DFunLike.congr_fun (he j hj) v
      rwa [(ih j).1 v hv,zero_add] at hh
    constructor
    · intro v hv
      rw [AddMonoidHom.add_apply,(ih i).1 v hv,zero_add]
      apply hz
      rw [← hc _ (iid_positive.mp ha i)]
      exact AddSubgroup.mem_map.mpr ⟨v,hv,rfl⟩
    have hh := hz _ (targets_le.mp hx a ha b hb)
    rw [map_sub,sub_eq_zero] at hh
    rw [← eval_add x D χ a i he,hh]
    exact congrArg (· + χ (∑ j, a j x)) (sum_congr rfl fun j _ => (ih j).2)

theorem dual_exact (p : Dist (G →+ F)) (q : Dist F)
    (hG : ∀ x : G, N • x = 0) (hF : ∀ b : F, N • b = 0)
    (hk : 2 ≤ k) :
    linearCase p q k ↔ ¬∃ m, contradictionAt p q k N m := by
  refine ⟨?_,dual_linear hG hF (by omega)⟩
  rintro ⟨x,J,⟨K,hc⟩,hx⟩ ⟨m,y,hy,_,ht⟩
  exact hy (linear_dual hk hc hx ht).2.symm

end
end ModuleSAT

