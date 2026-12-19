module
public import ModuleSAT.Universal

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Finite G] [Finite F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}
  {K : AddSubgroup G} {f g : Rate G} {r : ℝ}

/-- In a given row all maps descend to isomorphisms from G/K to
    F/J. The output subgroup is allowed to depend on that row. -/
def Component (w : Marks G F k) (K : AddSubgroup G) :=
  ∀ a, 0 < w a → ∃ J : AddSubgroup F, ∀ i, K.map (a i) = J ∧ J.comap (a i) = K

/-- The parameter is the probability assigned to the subgroup K. -/
def toss (hu : u ∈ Set.Icc (0:ℝ) 1) : Dist Bool :=
  ⟨fun b => if b then u else 1-u,by intro b;cases b;exact sub_nonneg.mpr hu.2;exact hu.1,
    by simp⟩

def shade (K : AddSubgroup G) (b : Bool) : AddSubgroup G := if b then K else ⊤

def binary (K : AddSubgroup G) (hu : u ∈ Set.Icc (0:ℝ) 1) :=
  (toss hu).image (shade K)

theorem toss_heads (hu : u ∈ Set.Icc (0:ℝ) 1) :
    chance (toss hu) (fun b => b = true) = u := by simp [chance,Dist.E,toss,mask]

theorem binary_E (hu : u ∈ Set.Icc (0:ℝ) 1) (f : Rate G) :
    (binary K hu).E f = u * f K + (1-u) * f ⊤ := by
  rw [binary,Dist.image_E]
  simp [Dist.E,toss,shade]

theorem binary_le {hu : u ∈ Set.Icc (0:ℝ) 1} {hs : s ∈ Set.Icc (0:ℝ) 1}
    (h : s ≤ u) : Below (binary K hu) (binary K hs) := by
  intro f hf
  rw [binary_E,binary_E]
  linarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hf (le_top : K ≤ ⊤)))]

def Isos (w : Marks G F k) := ∀ a, 0 < w a → ∀ i, Function.Bijective (a i)

theorem Isos.full (hw : Isos w) : FullMaps w :=
  fun a ha i => AddSubgroup.map_top_of_surjective _ (hw a ha i).2

theorem Isos.size (hw : Isos w) (hk : 1 ≤ k) : Nat.card G = Nat.card F := by
  obtain ⟨a,ha⟩ := w.positive
  exact Nat.card_congr (Equiv.ofBijective _ (hw a ha ⟨0,hk⟩))

theorem Isos.component (hw : Isos w) : Component w ⊥ := by
  intro a ha
  exact ⟨⊥,fun i => ⟨AddSubgroup.map_bot _,AddMonoidHom.ker_eq_bot _ (hw _ ha i).1⟩⟩

theorem Component.binary_msg (hK : Component w K) (hw : FullMaps w) (hk : 2 ≤ k)
    (ha : 0 < w a₁) (b : Fin k → Bool)
    (i : Fin k) (hz : f ⊤ = 0) :
    f (msg a₁ (shade K ∘ b) i) =
      mask (∀ j ∈ univ.erase i, b j = true) * f K := by
  by_cases h : ∀ j ∈ univ.erase i, b j = true
  · obtain ⟨J,hJ⟩ := hK _ ha
    have he : omitAt a₁ (shade K ∘ b) i = J := by
      have hh (j : Fin k) (hj : j ≠ i) :
          (Function.update (shade K ∘ b) i ⊥ j).map (a₁ j) = J := by
        rw [Function.update_of_ne hj,Function.comp_apply,h j (mem_erase.mpr ⟨hj,mem_univ _⟩)]
        exact (hJ j).1
      refine le_antisymm (iSup_le (fun j => ?_)) ?_
      · by_cases hj : j = i
        · simp [hj]
        exact (hh j hj).le
      have hn : (univ.erase i).Nonempty := by
        rw [← card_pos,card_erase_of_mem (mem_univ _),
          card_univ,Fintype.card_fin];omega
      obtain ⟨j,hj⟩ := hn
      exact le_trans (hh j (mem_erase.mp hj).1).ge (le_iSup (fun j =>
        (Function.update (shade K ∘ b) i ⊥ j).map (a₁ j)) j)
    rw [keep h,one_mul,msg,he,(hJ i).2]
  rw [drop h,zero_mul]
  push Not at h
  obtain ⟨j,hj,hb⟩ := h
  rw [hw.neighbor ha (mem_erase.mp hj).1 (by simp [shade,hb]),hz]

theorem Component.binary_charge (hK : Component w K) (hw : FullMaps w) (hk : 2 ≤ k)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hz : f ⊤ = 0) :
    charge (inbox w (binary K hu)) f = xorRate k u * f K := by
  rw [inbox_charge,← w.const (xorRate k u * f K)]
  refine eq_on_pos _ fun a ha => ?_
  rw [binary,← iid_map,Dist.sum]
  trans ∑ _i : Fin k, u^(k-1) * f K
  swap
  · rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,xorRate,mul_assoc]
  refine sum_congr rfl fun i _ => ?_
  have he := iid_subset (toss hu) (fun b => b = true) (univ.erase i)
  rw [toss_heads,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at he
  rw [← he,chance,← Dist.right]
  exact Dist.eq _ fun b => hK.binary_msg hw hk ha b i hz

end
end ModuleSAT

