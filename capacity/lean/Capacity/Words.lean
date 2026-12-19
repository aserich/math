module

public import Capacity.Systematic
public import Capacity.Decoder

/-! Separate sender constraints. Each key choice yields a linear code
whose whole side information is constant on every affine translate. -/
@[expose] public section
namespace Capacity
open Finset
noncomputable section

namespace Net
variable {ι : Type} (N : Net ι)

abbrev Leaf (i : ι) := Fin (N.P.n i) ⊕ Fin (N.P.k i)
abbrev Domain (i : ι) := N.Loc × N.Leaf i
abbrev Word (i : ι) := N.Domain i → B₂
abbrev Pinned := {z : N.F.Z // ¬N.F.free z} × N.H.G
abbrev Tests (i : ι) := (N.Pinned × N.Leaf i) ⊕ (N.Loc × Fin (N.P.n i))

def join (u : ∀ i,N.Word i) : N.Sheet :=
  fun l ↦ (fun j ↦ u j.1 (l,.inl j.2),fun j ↦ u j.1 (l,.inr j.2))

def select (w : N.Sheet) (i : ι) : N.Word i :=
  fun a ↦ Sum.elim (fun v ↦ (w a.1).1 ⟨i,v⟩) (fun u ↦ (w a.1).2 ⟨i,u⟩) a.2

@[simp] theorem join_select (w : N.Sheet) : N.join (N.select w) = w := by rfl
@[simp] theorem select_join (u : ∀ i,N.Word i) (i : ι) : N.select (N.join u) i = u i := by
  funext a
  rcases a with ⟨l,x|y⟩ <;> rfl

theorem select_add (w v : N.Sheet) (i : ι) :
    N.select (w+v) i = N.select w i + N.select v i := by
  funext a
  rcases a with ⟨l,x|y⟩ <;> rfl

def pick (i : ι) (q : Bool) (a : N.P.Label i) : N.Leaf i :=
  if q then .inl a.1 else .inr (N.P.split i a).1

def index (K : N.Keys) (i : ι) (l : N.Loc) (j : Fin (N.P.n i)) (p : Port) : N.Domain i :=
  let v := N.reverse K i p.1 (l,j,p.2)
  (v.1,N.pick i p.1 v.2)

theorem index_read (K : N.Keys) (w : N.Sheet) (i : ι)
    (l : N.Loc) (j : Fin (N.P.n i)) (p : Port) :
    N.readRow (N.toChecks K (N.tapped w)) l ⟨i,j⟩ p =
      N.select w i (N.index K i l j p) := by
  rcases p with ⟨q,a⟩
  cases q <;> rfl

def test (K : N.Keys) (i : ι) (w : N.Word i) : N.Tests i → B₂ :=
  Sum.elim (fun e ↦ w ((e.1.1.val,e.1.2),e.2)) (fun e ↦ ∑ p,w (N.index K i e.1 e.2 p))

def constraints (K : N.Keys) (i : ι) : N.Word i →+ (N.Tests i → B₂) :=
  AddMonoidHom.mk' (N.test K i) (by
    intro w v
    funext j
    cases j
    · rfl
    simp [test,sum_add_distrib])

def Compatible (K : N.Keys) (u v : N.Sheet) : Prop :=
  ∀ i,N.constraints K i (N.select u i) = N.constraints K i (N.select v i)

theorem pins_equal {K : N.Keys} {u v : N.Sheet} (h : N.Compatible K u v) :
    N.pin u = N.pin v := by
  funext l
  unfold pin
  by_cases hl : N.F.free l.1
  · rw [ite_eq_left hl,ite_eq_left hl]
  rw [ite_eq_right hl,ite_eq_right hl]
  apply Prod.ext
  · funext j
    exact congrFun (h j.1) (.inl ((⟨l.1,hl⟩,l.2),.inl j.2))
  funext j
  exact congrFun (h j.1) (.inl ((⟨l.1,hl⟩,l.2),.inr j.2))

theorem syndrome_equal {K : N.Keys} {u v : N.Sheet} (h : N.Compatible K u v) :
    N.syndrome K u = N.syndrome K v := by
  funext l j
  rcases j with ⟨i,j⟩
  unfold syndrome Ch.par
  simp only [N.index_read]
  exact congrFun (h i) (.inr (l,j))

theorem card_loc : Fintype.card N.Loc = N.F.L * Fintype.card N.H.G := by simp [Loc,Band.Z]
theorem card_domain (i : ι) :
    Fintype.card (N.Domain i) = (N.F.L*Fintype.card N.H.G)*(N.P.n i + N.P.k i) := by
  rw [Fintype.card_prod,N.card_loc,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]

theorem card_tests (i : ι) :
    Fintype.card (N.Tests i) = N.F.w*Fintype.card N.H.G*(N.P.n i+N.P.k i) +
      (N.F.L*Fintype.card N.H.G)*N.P.n i := by
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,Fintype.card_sum,
    Fintype.card_prod,N.F.public_count,N.card_loc,Fintype.card_fin,Fintype.card_fin]

def Room (M : ι → ℕ) := ∀ i,M i + N.F.w*(N.P.n i+N.P.k i)*Fintype.card N.H.G ≤
  N.F.L*N.P.k i*Fintype.card N.H.G

abbrev Matrices (K : N.Keys) (M : ι → ℕ) :=
  ∀ i,Binary.Generator (N.constraints K i) (M i)

theorem enough (M : ι → ℕ) (h : N.Room M) (i : ι) :
    M i + Fintype.card (N.Tests i) ≤ Fintype.card (N.Domain i) := by
  rw [N.card_domain,N.card_tests]
  have hh := h i
  linarith only [hh]

theorem generators (M : ι → ℕ) (h : N.Room M) (K : N.Keys) :
    Nonempty (N.Matrices K M) := by
  suffices hh : ∀ i,Nonempty (Binary.Generator (N.constraints K i) (M i)) from
    ⟨fun i ↦ Classical.choice (hh i)⟩
  intro i
  apply Binary.exists_generator
  rw [Fintype.card_fun,Fintype.card_fun,show Fintype.card B₂ = 2 from Fintype.card_fin _,
    ← pow_add]
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (N.enough M h i)

end Net
end
end Capacity

