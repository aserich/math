module
public import UE.WiringClasses

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {k n m l j : ℕ} {a c b p s y z ε δ : ℝ}

namespace Wiring


open scoped Classical

abbrev CodePair := (Fin 2 → Sym) × (Fin 3 → Fin 2)
abbrev Latin := {w : Diagram // Function.Injective (first w)}

def encode (z : CodePair) : Diagram where
  toFun p := (z.1 p.2 p.1,z.2 (z.1 p.2 p.1) + p.2)
  invFun p := ((z.1 (p.2-z.2 p.1)).symm p.1,p.2-z.2 p.1)
  left_inv := by rintro ⟨i,j⟩; simp
  right_inv := by rintro ⟨i,j⟩; simp

def pack (z : CodePair) : Latin := ⟨encode z,(z.1 0).injective⟩

theorem pack_inj : Function.Injective pack := by
  intro z w h
  have he : encode z = encode w := congrArg Subtype.val h
  apply Prod.ext
  · funext i; ext j : 1
    exact congrArg Prod.fst (DFunLike.congr_fun he (j,i))
  · funext i
    obtain ⟨j,hj⟩ := (z.1 0).surjective i
    have hh := DFunLike.congr_fun he (j,0)
    have h1 : z.1 0 j = w.1 0 j := congrArg Prod.fst hh
    have h2 : z.2 (z.1 0 j) + 0 = w.2 (w.1 0 j) + 0 := congrArg Prod.snd hh
    rwa [← h1,hj,add_zero,add_zero] at h2

theorem pack_surj : Function.Surjective pack := by
  rintro ⟨w,hw⟩
  let σ : Sym := Equiv.ofBijective (first w)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hw,rfl⟩)
  let t (a : Fin 3) := (w (σ.symm a,0)).2
  have ht (i : Fin 3) : (w (i,1)).2 = t (second w i) + 1 := by
    have hn : (w (i,1)).2 ≠ t (second w i) := by
      intro h
      have hh : w (i,1) = w (σ.symm (second w i),0) :=
        Prod.ext (σ.apply_symm_apply (second w i)).symm h
      exact (by decide : (1:Fin 2) ≠ 0) (congrArg Prod.snd (w.injective hh))
    exact (by decide : ∀ a b : Fin 2, a ≠ b → a = b+1) _ _ hn
  have h2 : Function.Injective (second w) := by
    intro i j h
    have hh : w (i,1) = w (j,1) := Prod.ext h (by rw [ht,ht,h])
    exact congrArg Prod.fst (w.injective hh)
  let τ : Sym := Equiv.ofBijective (second w)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨h2,rfl⟩)
  refine ⟨(fun i => if i = 0 then σ else τ,t),Subtype.ext ?_⟩
  apply Equiv.ext
  rintro ⟨i,j⟩
  fin_cases j
  · change (σ i, t (σ i) + 0) = w (i,0)
    rw [add_zero]
    refine Prod.ext ?_ ?_
    · rfl
    simp [t]
  · change (τ i,t (second w i) + 1) = w (i,1)
    exact Prod.ext rfl (ht i).symm

theorem card_latin : Fintype.card Latin = 288 := by
  rw [← Fintype.card_congr (Equiv.ofBijective pack ⟨pack_inj,pack_surj⟩)]
  simp [CodePair,Sym,Fintype.card_perm,Nat.factorial]

theorem total_diagrams : Fintype.card Diagram = 720 := by
  simp [Diagram,Label,Fintype.card_perm,Nat.factorial]

theorem enumeration :
    (univ.filter (fun w : Diagram => count w = 1)).card = 288 ∧
    (univ.filter (fun w : Diagram => count w = 2)).card = 432 := by
  let C := fun w => Function.Injective (first w)
  have he (w) : count w = 1 ↔ C w := by
    by_cases h : Function.Injective (first w)
    · exact iff_of_true (count_one w h) h
    · exact iff_of_false (by rw [count_two w h];decide) h
  have ht (w) : count w = 2 ↔ ¬C w := by
    by_cases h : Function.Injective (first w)
    · exact iff_of_false (by rw [count_one w h];decide) (not_not.mpr h)
    · exact iff_of_true (count_two w h) h
  have hc : (univ.filter C).card = 288 := by
    rw [← Fintype.card_subtype C]
    exact card_latin
  have h1 : univ.filter (fun w => count w = 1) = univ.filter C := by ext; simp [he]
  have h2 : univ.filter (fun w => count w = 2) = univ.filter (fun w => ¬C w) := by ext; simp [ht]
  rw [h1,h2]
  have hh := card_filter_add_card_filter_not (s:=univ) C
  rw [hc,card_univ,total_diagrams] at hh
  exact ⟨hc,by omega⟩

end Wiring

