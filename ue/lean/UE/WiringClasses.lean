module
public import UE.SixSymbols

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {k n m l j : ℕ} {a c b p s y z ε δ : ℝ}

namespace Wiring


open scoped Classical

def totalWords (F : Word → Prop) := (univ.filter F).card
def count (w : Diagram) := totalWords (satisfies w)

theorem restore (w : Diagram) : count w = totalWords (good (first w)) := by
  rw [count,show satisfies w = good (first w) from funext (fun v => propext (flatten w v))]

theorem total_latin : totalWords (good id) = 1 := by
  have he : good id = fun v => v = triple 2 4 4 :=
    funext fun v => propext (latin_solutions v)
  have hx : univ.filter (good id) = {triple 2 4 4} := by ext v; simp [he]
  simp [totalWords,hx]

theorem total_double (s : Fin 3) : totalWords (good (shape s)) = 2 := by
  let a := triple 2 1 (special s)
  let b := triple 2 4 (special s)
  have he : univ.filter (good (shape s)) = {a,b} := by
    ext v
    simp [double_solutions,a,b]
  have h : a ≠ b := fun he => (by decide : (1:F) ≠ 4) (congrFun he 1)
  simp [totalWords,he,h]

def relabel (σ : Sym) : Word ≃ Word where
  toFun v := v ∘ σ
  invFun v := v ∘ σ.symm
  left_inv v := by ext; simp
  right_inv v := by ext; simp

theorem total_invariant (σ : Sym) (p : Fin 3 → Fin 3) :
    totalWords (good (σ ∘ p)) = totalWords (good p) := by
  have he (v : Word) : good (σ ∘ p) v ↔ good p (relabel σ v) := by
    simp only [good,relabel,Equiv.coe_fn_mk,Function.comp_apply, Equiv.sum_comp σ v]
  rw [totalWords,totalWords,card_filter,card_filter,← (relabel σ).sum_comp (fun v =>
    if good p v then (1:ℕ) else 0)]
  simp [he]

theorem count_one (w : Diagram) (h : Function.Injective (first w)) : count w = 1 := by
  let σ : Sym := Equiv.ofBijective (first w)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨h,rfl⟩)
  exact (restore w).trans ((total_invariant σ id).trans total_latin)

theorem exists_name :
    ∀ a b : Fin 3, a ≠ b → ∃ d : F, code d 0 = a ∧ code d 2 = b := by decide

theorem no_three (w : Diagram)
    (h : first w 0 = first w 1) (h' : first w 1 = first w 2) : False := by
  let tag (i : Fin 3) := (w (i,0)).2
  have hh (i : Fin 3) : first w i = first w 2 := by
    fin_cases i
    · exact h.trans h'
    · exact h'
    · rfl
  have hinj : Function.Injective tag := by
    intro i j he
    exact (Prod.mk.inj (w.injective (Prod.ext ((hh i).trans (hh j).symm) he))).1
  have hb := Fintype.card_le_of_injective tag hinj
  simp at hb

theorem repeated (w : Diagram) (h : ¬Function.Injective (first w)) :
    ∃ (σ : Sym) (s : Fin 3), first w = σ ∘ shape s := by
  have hn : first w 0 = first w 1 ∨ first w 1 = first w 2 ∨ first w 0 = first w 2 := by
    by_contra! h'
    apply h
    obtain ⟨h0,h1,h2⟩ := h'
    intro i j
    fin_cases i <;> fin_cases j <;> simp [h0,h1,h2,Ne.symm h0,Ne.symm h1,Ne.symm h2]
  rcases hn with ha | ha | ha
  · have hb : first w 2 ≠ first w 1 := fun hh => no_three w ha hh.symm
    obtain ⟨d,h0,h2⟩ := exists_name _ _ hb
    refine ⟨code d, 2,?_⟩
    funext i; fin_cases i
    · exact ha.trans h2.symm
    · exact h2.symm
    · exact h0.symm
  · have hb : first w 0 ≠ first w 1 := fun hh => no_three w hh ha
    obtain ⟨d,h0,h2⟩ := exists_name _ _ hb
    refine ⟨code d, 0,?_⟩
    funext i; fin_cases i
    · exact h0.symm
    · exact h2.symm
    · exact ha.symm.trans h2.symm
  have hb : first w 1 ≠ first w 0 := fun hh => no_three w hh.symm (hh.trans ha)
  obtain ⟨d,h0,h2⟩ := exists_name _ _ hb
  refine ⟨code d, 1,?_⟩
  funext i; fin_cases i
  · exact h2.symm
  · exact h0.symm
  · exact ha.symm.trans h2.symm

theorem count_two (w : Diagram) (h : ¬Function.Injective (first w)) : count w = 2 := by
  obtain ⟨σ,s,hs⟩ := repeated w h
  rw [restore, hs, total_invariant,total_double]

end Wiring

