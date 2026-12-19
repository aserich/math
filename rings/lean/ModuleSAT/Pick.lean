module
public import ModuleSAT.Equations

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
  {p q : Dist X} {r : Dist Y} {a b c s t u ε δ : ℝ} {n m k l d j : ℕ}

theorem iid_pick (p : Dist X) {e : Fin l → Fin m} (he : Function.Injective e)
    (f : Config X l → ℝ) (g : Config X m → ℝ)
    (hg : ∀ i x a, g (Function.update x (e i) a) = g x) :
    (iid p m).E (fun x => f (x ∘ e) * g x) = (iid p l).E f * (iid p m).E g := by
  induction l with
  | zero =>
    rw [iid_zero,← Dist.left]
    exact Dist.eq _ fun x => by rw [Subsingleton.elim (x ∘ e) _]
  | succ l ih =>
    let e' := e ∘ Fin.succ
    have hu : Function.Injective e' := he.comp (Fin.succ_injective _)
    have hh (x : Config X m) (a : X) :
        Function.update x (e 0) a ∘ e = Fin.cons a (x ∘ e') := by
      funext i
      cases i using Fin.cases with
      | zero => simp
      | succ i =>
        rw [Function.comp_apply,Function.update_of_ne (he.ne (Fin.succ_ne_zero i)),Fin.cons_succ]
        rfl
    rw [iid_refresh p (e 0),iid_succ,← Dist.right]
    simp only [hh,hg]
    rw [Dist.swap]
    exact p.eq fun a => ih hu (fun x => f (Fin.cons a x)) fun i => hg i.succ

theorem iid_select (p : Dist X) {e : Fin l → Fin m} (he : Function.Injective e)
    (f : Config X l → ℝ) :
    (iid p m).E (fun x => f (x ∘ e)) = (iid p l).E f := by
  simpa using iid_pick p he f (fun _ => 1) (fun _ _ _ => rfl)

theorem chance_select (p : Dist X) {e : Fin l → Fin m} (he : Function.Injective e)
    (f : Config X l → Prop) :
    chance (iid p m) (fun x => f (x ∘ e)) = chance (iid p l) f :=
  iid_select p he (fun x => mask (f x))

theorem chance_congr {f g : X → Prop} (p : Dist X)
    (h : ∀ x, f x ↔ g x) : chance p f = chance p g :=
  congrArg (chance p) (funext fun x => propext (h x))

theorem chance_iid (p : Dist X) (m) (i : Fin m) (f : X → Prop) :
    chance (iid p m) (fun x => f (x i)) = chance p f := by
  rw [chance,iid_refresh p i]
  simp [chance]

end
end ModuleSAT

