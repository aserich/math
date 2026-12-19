module

public import Capacity.Program
public import Capacity.Compound

/-! Indexed instructions for the physical senders and receivers. Programs
are fixed before their input words and return every specified bit. -/
@[expose] public section
namespace Capacity
namespace MAC
open Logic

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i,Fintype (X i)]
    {Y : Type} [Fintype Y]

namespace Transmission
variable (E : Transmission X) (p : ℕ)

def Sends (i : ι) (n : ℕ) :=
  ∃ c : Circuit (Fin (E.bits i)) (E.T × X i), c.length ≤ n ∧
    ∀ (u : Bits (E.bits i)) j,c.eval (fun v ↦ binary (u v)) j =
      truthBit (E.send i u j.1 = j.2)

def Receives (f : (E.T → Y) → Net.Payload E.bits) :=
  ∃ c : Circuit (E.T × Y) (Index E.bits), c.length^(p+1) ≤ E.size^(p+2) ∧
    ∀ (u : E.T → Y) j,c.eval (fun v ↦ truthBit (u v.1 = v.2)) j = binary (f u j.1 j.2)

omit [Fintype ι] [DecidableEq ι] [∀ i,Fintype (X i)] in
theorem sends {i : ι} {n : ℕ} (h : Gates (payloadWires (E.bits i)) n
    (Set.range fun j : E.T × X i ↦ fun x ↦ truthBit (E.send i x j.1 = j.2))) :
    E.Sends i n :=
  realize (n:=n) (fun (v : Fin (E.bits i)) (x : Bits (E.bits i)) ↦ binary (x v))
    (fun j : E.T × X i ↦ fun x ↦ truthBit (E.send i x j.1 = j.2)) h

omit [Fintype ι] [DecidableEq ι] [∀ i,Fintype (X i)] [Fintype Y] in
theorem receives (f : (E.T → Y) → Net.Payload E.bits) {n : ℕ}
    (hn : n^(p+1) ≤ E.size^(p+2)) (h : Gates (symbols E.T Y) n (bitsOut f)) :
    E.Receives p f := by
  let x := fun v : E.T × Y ↦ fun u : E.T → Y ↦ truthBit (u v.1 = v.2)
  have he : symbols E.T Y ⊆ Set.range x := by
    rintro _ ⟨j,a,rfl⟩
    exact ⟨(j,a),rfl⟩
  obtain ⟨c,hc,ho⟩ := realize x (fun j : Index E.bits ↦ fun u ↦ binary (f u j.1 j.2))
    (h.input he)
  exact ⟨c,(Nat.pow_le_pow_left hc _).trans hn,ho⟩

end Transmission

namespace Coupled
variable {D : Coupled X} {d k p : ℕ} {ε : ℝ} {F : Class X} {R : ι → ℝ}

theorem Certified.programs (h : D.Certified F R d k p ε) :
    (∀ i,D.tx.Sends i (D.size^3)) ∧ ∀ W : Ch (Input X),Fintype.card W.Y ≤ k →
      D.tx.Receives p (D.read W) := by
  refine ⟨fun i ↦ D.tx.sends (h.encoder i),fun W hw ↦ ?_⟩
  obtain ⟨n,hn,ho⟩ := h.decoder W hw
  rw [← D.tx_size] at hn
  exact D.tx.receives p _ hn ho

theorem Both.programs [Nonempty Y] (h : D.Both Y F R d k p ε) :
    (∀ i,(D.trained Y).Sends i (D.size^3)) ∧
      (D.trained Y).Receives p (D.learn Y) := by
  obtain ⟨n,hn,ho⟩ := h.decoder
  exact ⟨fun i ↦ (D.trained Y).sends (h.encoder i),(D.trained Y).receives p _ hn ho⟩

end Coupled
end MAC
end Capacity
