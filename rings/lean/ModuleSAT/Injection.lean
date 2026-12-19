module
public import ModuleSAT.Transport
public import ModuleSAT.First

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
  {L : AddSubgroup F} {N : ℕ} [NeZero N] {R₀ : Mark G F k → AddSubgroup F}

theorem injection_bound (w : Marks G F k) (K : AddSubgroup G) (H L : AddSubgroup F)
    (R₀ : Mark G F k → AddSubgroup F)
    (hK : ∀ a, 0 < w a → ∀ i, (R₀ a).comap (a i) = K)
    (hL : ∀ a, 0 < w a → H ⊓ R₀ a = H ⊓ L)
    (hk : 2 ≤ k) (ht : 0 ≤ t) (hG : ∀ x : G, N • x = 0) (hF : ∀ x : F, N • x = 0) :
    cost H L * xorLoss k t ≤ pressure w H t := by
  let I := (G →+ ZMod N) × (F →+ ZMod N)
  let u : G →+ (I → ZMod N) := encodeBy Prod.fst K
  let f (J : AddSubgroup F) : F →+ (I → ZMod N) := encodeBy Prod.snd J
  have hu : u.ker = K := encode_ker hG (fun x => ⟨(x,0),rfl⟩) K
  have hf (J : AddSubgroup F) : (f J).ker = J :=
    encode_ker hF (fun x => ⟨(0,x),rfl⟩) J
  have h₁ (a) (ha : 0 < w a) (i) :
      ((f (R₀ a)).comp (a i)).ker = u.ker := by
    rw [encode_comp,hf,hu,hK a ha i]
  have h₂ (a) (ha : 0 < w a) :
      H ⊓ (f (R₀ a)).ker = H ⊓ (f L).ker := by rw [hf,hf,hL a ha]
  choose! T b hb using fun a ha => row_encoding a u (f L) (f (R₀ a)) (h₁ a ha) (h₂ a ha)
  have he : Translates w H (storeIn u) (storeIn (f L)) T b :=
    ⟨fun a ha => (hb a ha).1,fun a ha => (hb a ha).2.1,fun a ha => (hb a ha).2.2⟩
  have hh := he.lower hk ht
  rw [image_cost,storeIn_ker,hf] at hh
  exact hh

theorem projection_lower (w : Marks G F k) (K : AddSubgroup G) (H L : AddSubgroup F)
    (R₀ : Mark G F k → AddSubgroup F)
    (hK : ∀ a, 0 < w a → ∀ i, (R₀ a).comap (a i) = K)
    (hL : ∀ a, 0 < w a → H ⊓ R₀ a = H ⊓ L)
    (hk : 2 ≤ k) (ht : 0 ≤ t) :
    cost H L * xorLoss k t ≤ pressure w H t := by
  let : Fintype G := Fintype.ofFinite G
  let : Fintype F := Fintype.ofFinite F
  exact injection_bound w K H L R₀ hK hL hk ht (input_period F) (output_period G)

/-- Arbitrary joint rows of injections can only increase the deficit on a
    fixed target relative to the ordinary scalar prediction. -/
theorem injection_loss (h : ∀ a, 0 < w a → ∀ i, Function.Injective (a i))
    (hk : 2 ≤ k) (ht : 0 ≤ t) (H : AddSubgroup F) :
    hsize H * xorLoss k t ≤ pressure w H t := by
  rw [← cost_bot]
  exact projection_lower w ⊥ H ⊥ (fun _ => ⊥)
    (fun a ha i => AddMonoidHom.ker_eq_bot _ (h a ha i)) (fun _ _ => rfl) hk ht

end
end ModuleSAT

