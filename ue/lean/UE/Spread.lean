module
public import UE.RoofInitial

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
  {k n m l j h D : ℕ} {a b c t r p s ε δ : ℝ}
variable {F G : Board V} {S T : Finset V}
variable {P : UE.Dist V} {R : UE.Dist (Row V k)}
  {x : Table V m k} {y : Config V j}

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem spread_l1 (C : UE.Dist X) (D : UE.Dist Y) {f : X → Y → ℝ}
    (h : C.E (fun x => D.E fun y => f x y ^ 2) ≤ (C.E fun x => D.E (f x))^2 + a) :
    C.E (fun x => D.E fun y => |f x y - (C.E fun z => D.E (f z))|) ≤ √a := by
  apply Real.le_sqrt_of_sq_le
  refine (C.jensen_sq _).trans ((C.mono fun x => D.jensen_sq _).trans ?_)
  simp only [sq_abs,D.square,C.add,C.sub,C.left,C.const]
  linarith only [h]

theorem spread (C : UE.Dist X) (D : UE.Dist Y)
    {f : Config X m → Config Y j → ℝ}
    (hc : ∀ x y i t, |f x y - f (Function.update x i t) y| ≤ 1)
    (hd : ∀ x y i t, |f x y - f x (Function.update y i t)| ≤ 1) :
    let a := (iid C m).E fun x => (iid D j).E (f x)
    (iid C m).E (fun x => (iid D j).E fun y => |f x y - a|) ≤ √((m:ℝ)+j) := by
  apply spread_l1
  have hh (x : Config X m) (i : Fin m) (t : X) :
      |(iid D j).E (f x) - (iid D j).E (f (Function.update x i t))| ≤ 1 := by
    rw [← Dist.sub]
    exact Dist.abs_bound _ fun y => hc x y i t
  refine ((iid C m).mono fun x => iid_variance D (hd x)).trans ?_
  rw [Dist.add,Dist.const]
  linarith only [iid_variance C (f := fun x => (iid D j).E (f x)) hh]

def future (P : UE.Dist V) (h : ℕ) (x : Table V m k) (y : Config V j) :=
  (iid P h).E fun z => peak (grant (block x y) token z)

theorem future_zero (P : UE.Dist V) (x : Table V m k) (y : Config V j) :
    future P 0 x y = peak (block x y) := by simp [future,grant_zero]

theorem future_succ (P : UE.Dist V) (h : ℕ) (x : Table V m k) (y : Config V j) :
    future P (h+1) x y =
      P.E (fun u => future P h x (Fin.cons u y : Config V (j+1))) := by
  simp only [future,iid_succ,block_unary,grant_cons,grant_add]

theorem future_eq (P : UE.Dist V) (k m j h : ℕ) :
    (iid (iid P k) m).E (fun x => (iid P j).E (future P h x)) = volume P k m (j+h) := by
  induction h generalizing j with
  | zero =>
    rw [add_zero,volume]
    exact Dist.eq _ fun x => Dist.eq _ fun y => future_zero ..
  | succ h ih =>
    rw [← Nat.add_assoc, Nat.add_right_comm j h 1,← ih (j+1)]
    refine Dist.eq _ fun x => ?_
    rw [iid_succ,Dist.swap]
    exact Dist.eq _ fun y => future_succ .. 

theorem future_bound (P : UE.Dist V) (k m j h : ℕ) :
    (iid (iid P k) m).E (fun x => (iid P j).E fun y =>
      |future P h x y - volume P k m (j+h)|) ≤ √((m:ℝ)+j) := by
  rw [← future_eq]
  refine spread _ _ ?_ ?_
  · intro x y i t
    unfold future
    rw [← Dist.sub]
    apply Dist.abs_bound
    intro z
    simp only [block,grant_swap _ inside _ token _]
    exact peak_change _ inside_gain x i t
  intro x y i t
  unfold future
  rw [← Dist.sub]
  apply Dist.abs_bound
  intro z
  rw [block,block,grant_swap _ token y,grant_swap _ token (Function.update y i t)]
  exact peak_change _ token_gain y i t

theorem future_gain (P : UE.Dist V) (h : ℕ) (x : Table V m k) (y : Config V j) :
    future P 0 x y + h * share P x y ≤ future P h x y := by
  induction h generalizing j with
  | zero => simp
  | succ h ih =>
    rw [future_succ]
    have hn (u : V) : share P x y ≤ share P x (Fin.cons u y : Config V (j+1)) := by
      unfold share
      rw [block_unary]
      exact rate_mono _ ((block_ok ..).mono (token_gain _))
    let g (u : V) := future P 0 x (Fin.cons u y : Config V (j+1)) + h*share P x y
    have hg (u : V) : g u ≤ future P h x (Fin.cons u y : Config V (j+1)) :=
      le_trans (add_le_add_right
        (mul_le_mul_of_nonneg_left (hn u) (Nat.cast_nonneg (α := ℝ) h)) _) (ih _)
    refine le_trans ?_ (P.mono hg)
    simp only [g,Dist.add,Dist.const,future_zero,block_unary,
      (block_ok x y).step (token_gain _),share,rateIn,Nat.cast_succ]
    exact le_of_eq (by ring)

end
end UE

