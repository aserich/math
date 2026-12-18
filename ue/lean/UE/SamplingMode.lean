module
public import UE.Distinct

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {A M V : Type} [Fintype A] [Fintype M] [Fintype V] {k n m l j : ℕ}
  {a b c t r p s ε δ : ℝ} {P Q : UE.Dist A} {f g : A → ℝ}
variable {W : Rules A M k}
variable [DecidableEq A] [Nonempty V] {z : V → A}
variable [DecidableEq V] [Nonempty A]
variable {S : Finset V} {x : Table V m k}
variable {d : Market k} {Y : Sample V M m k}

inductive Sampling
  | replacement
  | distinct

def slots (mode : Sampling) (V : Type) [Fintype V] [Nonempty V] (k : ℕ) : UE.Dist (Row V k) :=
  match mode with
  | .replacement => iid (uniformLaw V) k
  | .distinct => favor (iid (uniformLaw V) k) (fun u => mask (Function.Injective u))
                   (fun _ => mask_nn _)

def law (W : Rules A M k) (mode : Sampling) (V : Type) [Fintype V] [Nonempty V] (m : ℕ) :=
  (iid (slots mode V k) m).prod (iid W.law m)

omit [Fintype A] [Nonempty A] [DecidableEq A] [DecidableEq V] in
theorem distinct_reweight (W : Rules A M k) (G : Sample V M m k → Prop) :
    distinctChance V k ^ m * chance (law W .distinct V m) G ≤ chance (game W V m) G := by
  rw [game,law,chance,chance,Dist.prod_E,Dist.prod_E]
  let f (x : Table V m k) := (iid W.law m).E fun s => mask (G (x,s))
  have he := favor_iid (P := iid (uniformLaw V) k) (f := fun u => mask (Function.Injective u))
    (fun _ => mask_nn _) m f
  refine he.le.trans (Dist.mono _ fun x => ?_)
  rw [← mask_all (fun i => Function.Injective (x i))]
  exact mul_le_of_le_one_left (Dist.nonneg _ fun _ => mask_nn _) (mask_le _)

omit [Fintype A] [Nonempty A] [DecidableEq A] in
theorem transfer (W : Rules A M k) (G : Sample V M m k → Prop) (mode : Sampling)
    (ha : 0 ≤ a) (hn : 2*(k:ℝ)^2 ≤ Fintype.card V) (hm : (m:ℝ) ≤ a*Fintype.card V)
    (h : chance (game W V m) G ≤ exp (-(2*a*k^2))*ε) :
    chance (law W mode V m) G ≤ ε := by
  apply le_of_mul_le_mul_left _ (exp_pos (-(2*a*k^2)))
  refine le_trans ?_ h
  cases mode with
  | replacement =>
    exact mul_le_of_le_one_left (chance_nn ..) (exp_le_one_iff.mpr (by apply neg_nonpos.mpr; positivity))
  | distinct =>
    exact (mul_le_mul_of_nonneg_right (distinct_many V hn hm)
      (chance_nn ..)).trans (distinct_reweight W G)

omit [Fintype A] [Nonempty A] [DecidableEq A] [DecidableEq V] in
theorem law_append (W : Rules A M k) (mode : Sampling) (m l)
    (f : Sample V M (m+l) k → ℝ) :
    (law W mode V (m+l)).E f =
      (law W mode V m).E fun X => (law W mode V l).E fun Y => f (join X Y) := by
  simp only [law,Dist.prod_E,join]
  rw [iid_append]
  apply Dist.eq
  intro x
  rw [Dist.swap (iid W.law m) (iid (slots mode V k) l)]
  exact Dist.eq _ fun y => iid_append W.law m l (fun s => f (Fin.append x y,s))

omit [Fintype A] [Nonempty A] [DecidableEq V] in
theorem rigid_mono (W : Rules A M k) (mode : Sampling) (V : Type) [Fintype V] [Nonempty V]
    (p t : ℝ) (hl : m ≤ l) :
    chance (law W mode V l) (fun X => ¬rigid W p t X) ≤
      chance (law W mode V m) (fun X => ¬rigid W p t X) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [chance,chance,law_append]
  apply Dist.mono
  intro X
  refine le_trans (Dist.mono _ ?_) (le_of_eq (Dist.const _ _))
  intro Y
  exact mask_mono fun h ⟨S,hS,hx⟩ => h ⟨S,hS,fun z hz =>
    hx z fun e => by simpa only [join,Fin.append_left] using hz (e.castAdd r)⟩

theorem large_enough (k : ℕ) : ∀ᶠ n : ℕ in atTop, 2*(k:ℝ)^2 ≤ n :=
  size_top.eventually (eventually_ge_atTop _)

end
end UE

