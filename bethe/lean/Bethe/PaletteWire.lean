module
public import Bethe.PaletteSample
public import Bethe.PalettePatch

@[expose] public section
namespace Bethe.PaletteCount
noncomputable section
open Real Finset Filter Topology Graph
open scoped Classical
open Bethe.Tree MeasureTheory
open Bipartite
variable {T : Bethe.Tree} {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
variable {d : ℕ} {δ c ε W : ℝ} {J : Type} [Fintype J] [Nonempty J]
    {v : J → T.V} {p : T.V → X → ℝ} {r : T.V → ℕ → X × X → ℝ}

omit [Nonempty X] in
theorem bipartite (e : Equiv.Perm (T.Stub v)) (hc : 0 < c) (a : X)
    (p : J → X → ℝ) (r : T.Stub v → X × X → ℝ) :
    score (system e hc) a (fun x => p x.1) r =
      (∑ j, (site a (T.b (v j)) (p j) +
        (∑ i : T.ports (v j), edge (T.w (v j) i.val) (r ⟨j,i⟩))/2))/(Fintype.card J:ℝ) := by
  unfold score
  change ((∑ z : J × Bool, site a (T.b (v z.1)) (p z.1)) +
    ∑ z : T.Stub v, edge (T.w (v z.1) z.2.val) (r z))/(Fintype.card (J × Bool):ℝ) = _
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,Fintype.sum_sigma,Fintype.card_prod,
    Nat.cast_mul,Fintype.card_bool,Nat.cast_ofNat,sum_add_distrib,← sum_div]
  ring

theorem sample_le (e : Equiv.Perm (T.Stub v)) (a : X) (hc : 0 < c)
    (hd : T.Cap d) (hW : T.Bounded W) (hX : (Fintype.card X:ℝ)-1 = c)
    (h : Decor T p r) (hδ : 0 < δ) (he : 0 < ε)
    (hs : ∀ w ∈ Set.Icc (0:ℝ) W, ∀ x, Law x → ∀ y, Law y →
      (∀ i, |x i-y i| ≤ (Fintype.card X+2:ℝ)*δ) → |site a w x-site a w y| < ε)
    (ht : ∀ w ∈ Set.Icc (0:ℝ) W, ∀ x, Law x → ∀ y, Law y →
      (∀ i, |x i-y i| ≤ (Fintype.card X+2:ℝ)*δ) → |edge (X:=X) w x-edge w y| < ε)
    (ha : ∀ z x, |p (v (e z).1) x - p (T.move (v z.1) z.2.val) x| < δ) :
    (∑ j, totalPay T a p r (v j))/(Fintype.card J:ℝ) ≤ (system e hc).bethe + (d+1:ℝ)*ε := by
  let u (j : J) := soft δ (p (v j))
  let t (z : T.Stub v) := r (v z.1) z.2.val
  let y (z : T.Stub v) := p (v (e z).1)
  let s (z : T.Stub v) := patch δ (t z) (y z)
  have h1 z : Law (t z) := h.joint _ _ z.2.property
  have h2 z : Law (y z) := h.law _
  have h3 z i : |y z i - cols (t z) i| < δ := by
    unfold t;rw [h.right _ _ z.2.property];exact ha _ _
  have h4 z : Law (s z) := patch_law (h1 z) (h2 z) hδ (h3 z)
  have huv : Trial (network e) (fun z => u z.1) s := by
    refine ⟨⟨fun i => ((h.law _).soft hδ).tot,fun z => ?_,fun z => (patch_cols _ _ _).symm⟩,
      fun i => ((h.law _).soft hδ).nn,fun z => (h4 z).nn⟩
    rw [show s z = _ from rfl,patch_rows (h1 z) (h2 z)]
    unfold t;rw [h.left _ _ z.2.property]
  have hv := upper (system e hc) a hX.symm huv
  rw [bipartite] at hv
  refine le_trans ?_ (add_le_add_left hv _)
  rw [← sub_le_iff_le_add',← sub_div,div_le_iff₀ (by positivity),mul_comm _ (Fintype.card J:ℝ),
    ← nsmul_eq_mul,← card_univ,← sum_const,← sum_sub_distrib]
  apply sum_le_sum
  intro j _
  have hj := (abs_lt.mp (hs _ ⟨T.hb (v j),hW.2.1 _⟩ _ (h.law (v j)) (u j) ((h.law _).soft hδ)
    (fun i => close (X:=X) hδ ((h.law _).mem i) ⟨hδ.le,by linarith⟩))).2
  have hk : T.star (bond T r) (v j) - (∑ i : T.ports (v j), edge (T.w (v j) i.val) (s ⟨j,i⟩))
      ≤ d*ε := by
    rw [Bethe.Tree.star,← sum_attach,show (T.ports (v j)).attach = univ from rfl,← sum_sub_distrib]
    apply le_trans (b:=∑ _ : T.ports (v j), ε)
    · exact sum_le_sum (fun i _ => (abs_lt.mp (ht _ ⟨T.hw (v j) i.val,hW.2.2 _ _⟩ _ (h1 ⟨j,i⟩)
        _ (h4 ⟨j,i⟩) (patch_close (h1 ⟨j,i⟩) hδ (h3 _)))).2.le)
    rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd (v j)) he.le
  unfold totalPay node
  linarith only [hj,hk,mul_nonneg (Nat.cast_nonneg d) he.le]
end
end Bethe.PaletteCount
