module
public import Sockets.Assessment

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {Y : Type} {n k : ℕ} {tag : Fin k → Y} {i j : Fin k}
  {e v : Design (n+1) tag} {x y : Wire n k} {a b C δ : ℝ} {w : Fin k → Wire (n+1) k}
  {f : Design (n+1) tag → ℝ}

theorem liftSlot_inj : Function.Injective (liftSlot (n := n) (k := k)) := by
  intro x y he
  exact Prod.ext (Fin.succ_injective _ (congrArg Prod.fst he)) (congrArg (Prod.snd (α := Fin (n+1))) he)

theorem wireCases (x : Wire (n+1) k) : (∃ i, x = (0,i)) ∨ ∃ y, x = liftSlot y := by
  rcases x with ⟨r,j⟩
  cases r using Fin.cases with
  | zero => exact Or.inl ⟨_,rfl⟩
  | succ r => exact Or.inr ⟨(r,j),rfl⟩

def embedSlots (g : Wire n k → Wire n k) (x : Wire (n+1) k) : Wire (n+1) k :=
  Fin.cases (0,x.2) (fun r => liftSlot (g (r,x.2))) x.1

@[simp] theorem embed_zero (g : Wire n k → Wire n k) (i : Fin k) :
    embedSlots g (0,i) = (0,i) := rfl

@[simp] theorem embed_old (g : Wire n k → Wire n k) (x : Wire n k) :
    embedSlots g (liftSlot x) = liftSlot (g x) := rfl

theorem embed_cancel (g h : Wire n k → Wire n k) (l : Function.LeftInverse h g) :
    Function.LeftInverse (embedSlots h) (embedSlots g) := by
  intro x
  rcases wireCases x with ⟨i,rfl⟩ | ⟨y,rfl⟩
  · rfl
  rw [embed_old,embed_old,l y]

def embedDesign (g : Design n tag) : Design (n+1) tag :=
  ⟨⟨embedSlots g.val,embedSlots g⁻¹.val,embed_cancel _ _ (deck_inv g),
    embed_cancel _ _ (deck_inv' g)⟩,by
    intro x
    rcases wireCases x with ⟨i,rfl⟩ | ⟨y,rfl⟩
    · rfl
    exact wire_tag g y⟩

@[simp] theorem embedDesign_zero (g : Design n tag) (i : Fin k) :
    (embedDesign g).val (0,i) = (0,i) := rfl

@[simp] theorem embedDesign_old (g : Design n tag) (x : Wire n k) :
    (embedDesign g).val (liftSlot x) = liftSlot (g.val x) := rfl

theorem embedDesign_mul (g h : Design n tag) :
    embedDesign (g*h) = embedDesign g * embedDesign h := by
  apply deck_ext
  intro x
  rcases wireCases x with ⟨i,rfl⟩ | ⟨y,rfl⟩ <;> rfl

theorem of_stabilizer (h : ∀ i, e.val (0,i) = (0,i)) :
    ∃ g : Design n tag, e = embedDesign g := by
  have he (x : Wire n k) : ∃ y, e.val (liftSlot x) = liftSlot y := by
    rcases wireCases (e.val (liftSlot x)) with ⟨i,hi⟩ | r
    · have h0 := congrArg Prod.fst (e.val.injective (hi.trans (h i).symm))
      exact (Fin.succ_ne_zero x.1 h0).elim
    exact r
  choose g hg using he
  have hi : Function.Injective g := fun x y hxy =>
    liftSlot_inj (e.val.injective ((hg x).trans ((congrArg liftSlot hxy).trans (hg y).symm)))
  let d : Design n tag := ⟨Equiv.ofBijective g ⟨hi,Finite.surjective_of_injective hi⟩,
    fun x => by
      have hw := wire_tag e (liftSlot x)
      rw [hg] at hw
      exact hw⟩
  refine ⟨d,deck_ext fun x => ?_⟩
  rcases wireCases x with ⟨i,rfl⟩ | ⟨y,rfl⟩
  · exact h i
  exact hg y

def origins (e : Design (n+1) tag) (i : Fin k) := e⁻¹.val (0,i)

theorem origins_inj (e : Design (n+1) tag) : Function.Injective (origins e) :=
  fun _ _ h => congrArg Prod.snd (e⁻¹.val.injective h)

theorem origins_tag (e : Design (n+1) tag) (i : Fin k) : tag (origins e i).2 = tag i :=
  wire_tag e⁻¹ (0,i)

theorem origins_at (e : Design (n+1) tag) (i : Fin k) {x : Wire (n+1) k} :
    origins e i = x ↔ e.val x = (0,i) := by
  constructor
  · rintro rfl
    exact deck_inv' _ _
  intro h
  exact (congrArg e⁻¹.val h.symm).trans (deck_inv _ _)

def orbitAvg (f : Design (n+1) tag → ℝ) (e : Design (n+1) tag) :=
  (wireLaw n tag).E fun g => f (embedDesign g * e)

theorem orbitAvg_eq (f : Design (n+1) tag → ℝ) (he : origins e = origins v) :
    orbitAvg f e = orbitAvg f v := by
  obtain ⟨g,hg⟩ := of_stabilizer (e := e*v⁻¹) fun i => by
    rw [deck_mul]
    exact (origins_at e i).mp (congrFun he _)
  have he' : e = embedDesign g * v := by rw [← hg,inv_mul_cancel_right]
  rw [orbitAvg,he']
  simp only [← mul_assoc,← embedDesign_mul]
  exact mean_right g (fun z => f (embedDesign z * v))

theorem orbitAvg_range (h : SwapBound f C) (e v : Design (n+1) tag) :
    |orbitAvg f e - orbitAvg f v| ≤ k*C := by
  obtain ⟨g,hg,_,hd⟩ := placement (t := kind (n+1) tag) (P := fun _ => True)
    (origins_inj e) (origins_inj v) (fun i => (origins_tag e i).trans (origins_tag v i).symm)
    (fun _ => trivial) (fun _ => trivial)
  have he : origins e = origins (v*g) := by
    funext i
    exact ((origins_at _ i).mpr (by rw [deck_mul,hg];exact deck_inv' v _)).symm
  rw [orbitAvg_eq f he,orbitAvg,orbitAvg,← Dist.sub]
  refine (wireLaw n tag).abs_bound fun u => ?_
  simpa only [Fintype.card_fin,mul_one,mul_assoc] using
    hd _ _ (h.shift (embedDesign u * v)) 1

end
end Sockets

