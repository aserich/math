module

public import Capacity.Counter

/-! Selection by a vector of histograms. For fixed alphabets only
polynomially many different vectors have to be considered. -/
@[expose] public section
namespace Capacity
open Finset Training
noncomputable section

namespace Gates

def histCost (a z m n : ℕ) := a*(z*(m*(n+(m+1))+1)+1)
def selectCost (a z m n k : ℕ) := ((m+1)^z)^a * (histCost a z m n+k+1+1)

variable {U A Z : Type} [Fintype A] [Fintype Z] {S : Wires U}
    {m n k : ℕ} (v : U → Samples A Z m)
    (h : ∀ a i z,Gates S n {fun u ↦ truthBit (v u a i = z)})

def summarize (u : U) := fun a ↦ hist (v u a)
include h

theorem hist_test (b : A → Freq Z m) :
    Gates S (histCost (Fintype.card A) (Fintype.card Z) m n)
      {fun u ↦ truthBit (summarize v u = b)} := by
  let e := fun a z u ↦ count (v u a) z = (b a).count z
  have he (a : A) (z : Z) : Gates S (m*(n+(m+1))) {fun u ↦ truthBit (e a z u)} :=
    count_eq (fun u ↦ v u a) z (fun j ↦ h a j z) ((b a).vec z)
  have he' (a : A) :
      Gates S (Fintype.card Z*(m*(n+(m+1))+1)) {fun u ↦ truthBit (∀ z ∈ univ,e a z u)} := by
    rw [← card_univ]
    exact all _ _ (fun z _ ↦ he a z)
  have eq (u : U) : (summarize v u = b) = (∀ a ∈ univ,∀ z ∈ univ,e a z u) := by
    apply propext
    constructor
    · rintro rfl a _ z _
      rfl
    intro hh
    exact funext fun a ↦ Freq.ext (funext fun z ↦ hh a (mem_univ _) z (mem_univ _))
  simp_rw [eq]
  rw [histCost,← card_univ]
  exact all _ _ (fun a _ ↦ he' a)

theorem by_hist (f : (A → Freq Z m) → U → Bool)
    (hf : ∀ b,Gates S k {f b}) :
    Gates S (selectCost (Fintype.card A) (Fintype.card Z) m n k)
      {fun u ↦ f (summarize v u) u} := by
  classical
  have hg (b : A → Freq Z m) : Gates S k {fun u ↦ truthBit (f b u = true)} := by
    have hu : (fun u ↦ truthBit (f b u = true)) = f b :=
      funext fun _ ↦ (truthBit_ext Iff.rfl).symm
    rw [hu]
    exact hf b
  let p := fun b u ↦ summarize v u = b ∧ f b u = true
  have he (u : U) : f (summarize v u) u = truthBit (∃ b ∈ univ,p b u) := by
    apply truthBit_ext
    constructor
    · exact fun h0 ↦ ⟨_,mem_univ _,rfl,h0⟩
    rintro ⟨b,_,h1,h2⟩
    rwa [h1]
  rw [funext he]
  refine (any univ p (fun b _ ↦ (hist_test v h b).conj (hg b))).more ?_
  rw [card_univ,Fintype.card_fun,selectCost]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Freq.size _ _) _)

end Gates
end
end Capacity

