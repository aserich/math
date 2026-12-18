module
public import UE.Reward

@[expose] public section
namespace UE
open Real Finset Filter Topology
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
  {k n m l j h D : ℕ} {a b c t r p s ε δ : ℝ}
variable {F G : Board V} {S T : Finset V}
variable {X Y : Type} {rwd : X → Board V} {swd : Y → Board V} 
  {x : Config X m} {y : Config Y l}

def grant (F : Board V) (rwd : X → Board V) (x : Config X m) :=
  F + ∑ i, rwd (x i)

omit [Fintype V] [DecidableEq V] in
theorem grant_apply (F : Board V) (rwd : X → Board V) (x : Config X m) (S) :
    grant F rwd x S = F S + ∑ i, rwd (x i) S := by
  simp [grant]

omit [Fintype V] [DecidableEq V] in
theorem grant_zero (F : Board V) (rwd : X → Board V) (x : Config X 0) :
    grant F rwd x = F := by simp [grant]

omit [Fintype V] [DecidableEq V] in
theorem grant_cons (F : Board V) (rwd : X → Board V) (u : X) (x : Config X m) :
    grant F rwd (Fin.cons u x : Config X (m+1)) = grant F rwd x + rwd u := by
  simp [grant, Fin.sum_univ_succ,add_comm,add_left_comm]

omit [Fintype V] [DecidableEq V] in
theorem grant_add (F G : Board V) (rwd : X → Board V) (x : Config X m) :
    grant (F+G) rwd x = grant F rwd x + G := by simp [grant,add_right_comm]

omit [Fintype V] [DecidableEq V] in
theorem grant_swap (F : Board V) (rwd : X → Board V) (x : Config X m)
    (swd : Y → Board V) (y : Config Y l) :
    grant (grant F rwd x) swd y = grant (grant F swd y) rwd x := by
  simp [grant,add_right_comm]

omit [Fintype V] in
theorem Legal.grant (hf : Legal F) (hr : ∀ i, UnitGain (rwd i)) (x : Config X m) :
    Legal (UE.grant F rwd x) := by
  induction m with
  | zero => rwa [grant_zero]
  | succ n ih =>
    rw [← Fin.cons_self_tail x,grant_cons]
    exact (ih _).add (hr _).legal

theorem Legal.enlarge (hf : Legal F) (hr : ∀ i, UnitGain (rwd i)) (x : Config X m) :
    topSet F ⊆ topSet (UE.grant F rwd x) := by
  induction m with
  | zero => simp [grant_zero]
  | succ n ih =>
    rw [← Fin.cons_self_tail x,grant_cons]
    exact (ih _).trans ((hf.grant hr _).mono (hr _))

theorem peak_change (F : Board V) (hr : ∀ i, UnitGain (rwd i))
    (x : Config X m) (j : Fin m) (a : X) :
    |peak (grant F rwd x) - peak (grant F rwd (Function.update x j a))| ≤ 1 := by
  have ht (S : Finset V) :
      |grant F rwd x S - grant F rwd (Function.update x j a) S| ≤ 1 := by
    have hu : ∑ i ∈ univ.erase j, rwd (Function.update x j a i) S =
        ∑ i ∈ univ.erase j, rwd (x i) S :=
      sum_congr rfl fun i hi => by rw [Function.update_of_ne (mem_erase.mp hi).1]
    simp only [grant_apply,← add_sum_erase _ _ (mem_univ j),hu,Function.update_self]
    rw [abs_le]
    constructor <;> linarith only [((hr a).bounds S).1,((hr a).bounds S).2,
      ((hr (x j)).bounds S).1,((hr (x j)).bounds S).2]
  let G := grant F rwd x
  let H := grant F rwd (Function.update x j a)
  change |peak G - peak H| ≤ 1
  have ha (S) : -1 ≤ G S - H S ∧ G S - H S ≤ 1 := abs_le.mp (ht S)
  rw [abs_le]
  constructor
  · have hh : -1 ≤ G (topSet H) - peak H := (ha (topSet H)).1
    linarith only [hh,to_peak G (topSet H)]
  · have hh : peak G - H (topSet G) ≤ 1 := (ha (topSet G)).2
    linarith only [hh,to_peak H (topSet G)]

def hall (b : ℝ) (x : Table V m k) := peak (grant (debit V b) inside x)

end
end UE

