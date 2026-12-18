module
public import OnePool.Switching

@[expose] public section
open Real Selection Sockets OnePool MeasureTheory Finset Filter Topology
noncomputable section
namespace Codes.Density

namespace Wiring
open Profiles
open scoped Classical
section
variable {X Y S T : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Fintype S]
  [DecidableEq S] {t : S → T}
  {a : X → Owner T Bool 2} {r : Y → Profiles.Check T Bool 2}

theorem localized (q : Quantity) (f g : Places (X:=X) r)
    (J : Finset Y) (he : ∀ i ∉ J, f i = g i) :
    |q.fixed a r f - q.fixed a r g| ≤ 16 * J.card := by
  let p := joint (fun x => (a x).prior)
  let G := ∏ x, useOwner (a x) x
  let H := fun (u : Places (X:=X) r) i => useCheck (r i) (u i)
  let common := G * ∏ i ∈ univ \ J, H f i
  have stop (u : Places (X:=X) r) (hu : ∀ i ∉ J, u i = f i) :
      |q.fixed a r u - q.pay p common| ≤ 4*2*J.card := by
    have e : q.fixed a r u = q.pay p (common * ∏ i ∈ J, H u i) := by
      change q.pay p (G * ∏ i, H u i) = _
      unfold common
      rw [mul_assoc, ← prod_sdiff (subset_univ J) (f:=H u)]
      have hv : (∏ i ∈ univ \ J, H u i) = ∏ i ∈ univ \ J, H f i :=
        prod_congr rfl fun i hi => congrArg (useCheck (r i)) (hu i (mem_sdiff.mp hi).2)
      rw [hv]
    rw [e]
    exact q.erase_many _ _ (H u) (fun i => (r i).ok.map _) J
  exact (abs_sub_le _ (q.pay p common) _).trans (by
    rw [abs_sub_comm (q.pay p common)]; linarith only [stop f (fun _ _ => rfl),
      stop g (fun i hi => (he i hi).symm)])

omit [Fintype S] in
theorem switch_bound (F : Plan a r t) (q : Quantity) :
    SwapBound (fun e => q.fixed a r (F.places e)) 32 := by
  intro e z x y h
  let J : Finset Y := {F.rows.owner (z.val.symm x), F.rows.owner (z.val.symm y)}
  have hj : (J.card:ℝ) ≤ 2 := by
    unfold J
    have hu := card_insert_le (F.rows.owner (z.val.symm x)) {F.rows.owner (z.val.symm y)}
    rw [card_singleton] at hu
    exact_mod_cast hu
  refine (localized q _ _ J ?_).trans (by linarith only [hj])
  intro i hi
  funext j
  let s := F.rows.number ⟨i,j⟩
  have hx : z.val s ≠ x := by
    intro he
    exact hi (mem_insert.mpr (.inl (by rw [← he,Equiv.symm_apply_apply]; exact (F.rows.owns ⟨i,j⟩).symm)))
  have hy : z.val s ≠ y := by
    intro he
    exact hi (mem_insert.mpr (.inr (mem_singleton.mpr (by rw [← he,Equiv.symm_apply_apply]; exact (F.rows.owns ⟨i,j⟩).symm))))
  change F.vars.owner (e.val (Equiv.swap x y (z.val s))) = F.vars.owner (e.val (z.val s))
  rw [Equiv.swap_apply_of_ne_of_ne hx hy]
end

variable {n : ℕ} (B : Packet Unit Bool 2)
def hidden (B : Packet Unit Bool 2) (e : Design n B.t) :=
  remaining (iid B.P.model.prior n) (network B.P.model (Sockets.full Bool B.k n) e)

theorem conditional_bound (n : ℕ) : SwapBound (hidden B (n:=n)) 32 := by
  have he (e : Design n B.t) : hidden B e =
      entropy (iid B.P.model.prior n) - Quantity.information.fixed (fun x : Wire n B.d => B.a x.2)
        (fun j : Wire n B.m => B.r j.2) ((B.expand n).places e) := by
    have h := (B.good (by norm_num)).ready
    have hc := h.net (legal_full h.ge) e
    rw [B.single,Quantity.pay,B.table]
    exact ((hc.out_test _ entropy_ct).trans (hc.entropy_identity _)).trans
      (congrArg (entropy (iid B.P.model.prior n) - ·) (Inference.finite_info hc _).symm)
  intro e z x y h
  rw [he,he,sub_sub_sub_cancel_left,abs_sub_comm]
  exact switch_bound (B.expand n) .information e z x y h
end Wiring
end Codes.Density
