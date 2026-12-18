module
public import Sockets.InfoIdentity

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S Q Y : Type} {n k m d N j l : ℕ} {a b C c t δ ε : ℝ}
  {tag : Fin k → Y} {i u : Fin k} {r z : Fin n} {D E : Fin k → Rate Q}
variable [Fintype S] {M : Model S Q k} {A A' : Sheet Q k n} {e σ τ : Design n tag}
  {K L : Rate (Config S n)} {p : Dist S} {q : Dist (Config S n)}

variable [DecidableEq Y] [Fintype Q] {w : Fin k → Wire n k} {f : Config Q k → ℝ}

theorem iid_subsample (p : Dist S) {v : Fin k → Fin n} (h : Function.Injective v)
    (g : Config S k → ℝ) :
    (iid p n).E (fun z => g (z ∘ v)) = (iid p k).E g := by
  induction k with
  | zero =>
    rw [iid_zero]
    exact ((iid p n).eq (g := fun _ => g Fin.elim0)
      (fun z => congrArg g (funext fun i => i.elim0))).trans (Dist.const _ _)
  | succ k ih =>
    let u : Fin n → Dist S := fun _ => p
    have hu : iid p n = joint u := rfl
    have hv (z : Config S n) (x : S) :
        Function.update z (v 0) x ∘ v = Fin.cons x (z ∘ Fin.tail v) := by
      funext i
      cases i using Fin.cases with
      | zero => simp
      | succ i => simp [Fin.tail,Function.update_of_ne (h.ne (Fin.succ_ne_zero i))]
    have hi : Function.Injective (Fin.tail v) := fun _ _ e => Fin.succ_injective _ (h e)
    rw [iid_succ,hu,← refresh_joint u (v 0),Dist.swap]
    refine p.eq fun x => ?_
    simp only [hv]
    exact ih hi (fun z => g (Fin.cons x z))

omit [DecidableEq Y] [Fintype Q] in
theorem prior_use (M : Model S Q k) (h : Function.Injective (Prod.fst ∘ w))
    (f : Config Q k → ℝ) :
    (iid M.prior n).E (fun z => f (select M w z)) =
      (iid M.prior k).E (fun z => f fun i => M.port (w i).2 (z i)) :=
  iid_subsample M.prior h fun z => f fun i => M.port (w i).2 (z i)

variable [NeZero n]

def allSlots (n : ℕ) [NeZero n] (tag : Fin k → Y) (i : Fin k) : Dist (Wire n k) :=
  target tag univ_nonempty i

theorem allSlots_image (e : Design n tag) (i : Fin k) :
    (allSlots n tag i).image e.val = allSlots n tag i := by
  apply image_via (allSlots n tag i) e.val
  intro x
  simp only [allSlots,target,Dist.prod_apply,lottery_at,mem_univ,ite_true,routes_at,wire_tag]

theorem allSlots_first (n : ℕ) [NeZero n] (tag : Fin k → Y) (i : Fin k) (y : Fin n) :
    (allSlots n tag i).E (fun x => if x.1 = y then 1 else 0) = (n:ℝ)⁻¹ := by
  rw [allSlots,target_E]
  simp [Dist.E,lottery_at,mul_ite]

theorem allSlots_second (n : ℕ) [NeZero n] (tag : Fin k → Y) (i : Fin k) :
    (allSlots n tag i).image Prod.snd = routes tag i := by
  refine Dist.ext_E fun g => ?_
  rw [Dist.image_E,allSlots,target_E]
  simp only [Dist.const]

theorem independent_cost (M : Model S Q k) (hr : M.routing = routes tag)
    (n : ℕ) [NeZero n] (f : Config Q k → ℝ) :
    (joint (allSlots n tag)).E
      (fun w => (iid M.prior k).E fun z => f fun i => M.port (w i).2 (z i)) =
    (joint (slotPrior M)).E f := by
  let G (x : Fin k → Fin k) (z : Config S k) := f fun i => M.port (x i) (z i)
  have he := joint_transform_E (allSlots n tag) (fun _ => Prod.snd)
    (fun x => (iid M.prior k).E (G x))
  simp only [allSlots_second,← hr] at he
  refine he.trans ?_
  rw [pair_average _ _ G]
  exact joint_transform_E (fun i => (M.routing i).prod M.prior)
    (fun _ z => M.port z.1 z.2) f

end
end Sockets

