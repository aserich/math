module
public import ModuleSAT.Pruning

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F : Type} [AddCommGroup G] [AddCommGroup F] [Fintype G] [Fintype F]
  {p : Dist (G →+ F)} {q : Dist F} {N k n m h l j : ℕ} [NeZero N]
  {χ : F →+ ZMod N} {d e : G →+ ZMod N} {y z u : ZMod N}
  {a : Mark G F k} {b : F} {D : Fin k → G →+ ZMod N}
  {W : Fin k → ZMod N} {M : Fin k → ℕ} {i : Fin k}

omit [NeZero N] in
theorem produces.multiple (hp : produces p q k N d y m) (l : ℕ) :
    produces p q k N (l • d) (l • y) (l*m) := by
  induction l with
  | zero => simpa using empty_tree p q k N
  | succ l ih => simpa only [succ_nsmul,Nat.succ_mul] using ih.join hp

def pairs (p : Dist (G →+ F)) (q : Dist F) (k N : ℕ) [NeZero N] :
    AddSubgroup ((G →+ ZMod N) × ZMod N) where
  carrier := {u | ∃ m, produces p q k N u.1 u.2 m}
  zero_mem' := ⟨0,empty_tree p q k N⟩
  add_mem' := by
    rintro ⟨d,y⟩ ⟨e,z⟩ ⟨m,hm⟩ ⟨n,hn⟩
    exact ⟨_,hm.join hn⟩
  neg_mem' := by
    rintro ⟨d,y⟩ ⟨m,hm⟩
    change produces p q k N d y m at hm
    have hh := hm.multiple (N-1)
    rw [sub_nsmul d (show 1 ≤ N from NeZero.pos N),sub_nsmul y (show 1 ≤ N from NeZero.pos N),character_period,zmod_period,
      one_smul,one_smul,zero_add,zero_add] at hh
    exact ⟨_,hh⟩

def boundary (p : Dist (G →+ F)) (q : Dist F) (k N : ℕ) [NeZero N] :=
  (pairs p q k N).map (AddMonoidHom.fst _ _)

def represented (p : Dist (G →+ F)) (q : Dist F) (k N : ℕ) [NeZero N] (x : G) :=
  ∀ d y, (d,y) ∈ pairs p q k N → d x = y

theorem has_label {x : G} (hr : represented p q k N x) (hd : d ∈ boundary p q k N) :
    ∃ m, produces p q k N d (d x) m := by
  obtain ⟨⟨d,y⟩,hm,rfl⟩ := AddSubgroup.mem_map.mp hd
  rw [show AddMonoidHom.fst (G →+ ZMod N) (ZMod N) (d,y) = d from rfl,hr d y hm]
  exact hm

omit [NeZero N] [Fintype F] [Fintype G] in
theorem eval_add (x : G) (D : Fin k → G →+ ZMod N) (χ : F →+ ZMod N)
    (a : Mark G F k) (i : Fin k) (he : ∀ j, j ≠ i → D j + χ.comp (a j) = 0) :
    (∑ j, D j x) + χ (∑ j, a j x) = (D i + χ.comp (a i)) x := by
  rw [map_sum,← sum_add_distrib]
  exact Fintype.sum_eq_single i (fun j hj => DFunLike.congr_fun (he j hj) x)

theorem propagate {x : G} (hr : represented p q k N x) (hG : ∀ x : G, N • x = 0)
    (ha : 0 < iid p k a) (hb : 0 < q b) (χ : F →+ ZMod N) (i : Fin k)
    (he : ∀ j, j ≠ i → ∀ u ∈ annihilator (boundary p q k N), χ (a j u) = 0) :
    (∀ u ∈ annihilator (boundary p q k N), χ (a i u) = 0) ∧ χ (b - ∑ j, a j x) = 0 := by
  let D (j : Fin k) : G →+ ZMod N := if j = i then 0 else -χ.comp (a j)
  have he' (j) (hj : j ≠ i) : D j + χ.comp (a j) = 0 := by simp [D,hj]
  have hs (j) : D j ∈ boundary p q k N := by
    by_cases hj : j = i
    · simp [D,hj]
    rw [show D j = -χ.comp (a j) from ite_eq_right hj]
    exact AddSubgroup.neg_mem _ (ann_mem hG (he j hj))
  choose M hM using fun j => has_label hr (hs j)
  have hh := produces.step ha hb χ i hM he'
  have hu : (D i + χ.comp (a i), (∑ j, D j x) + χ b) ∈ pairs p q k N := ⟨_,hh⟩
  constructor
  · intro u hm
    have hd := mem_ann.mp hm (D i + χ.comp (a i)) (AddSubgroup.mem_map.mpr ⟨_,hu,rfl⟩)
    simpa [D] using hd
  rw [map_sub,sub_eq_zero]
  exact add_left_cancel ((hr _ _ hu).symm.trans (eval_add x D χ a i he').symm)

end
end ModuleSAT

