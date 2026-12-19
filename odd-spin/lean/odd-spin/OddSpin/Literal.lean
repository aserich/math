module

public import OddSpin.Columns

@[expose] public section

namespace OddSpin.Boolean
open Kernel
noncomputable section


/-!
Quenched independent literal signs. Each sign is shared by all
descendants of its own label.
-/

variable {ms : List ℝ} {p : ℕ}

def coin : Law Bool :=
  ⟨2,by decide,fun _ => 1/2, by intro; norm_num, by norm_num [Fin.sum_univ_two],
    fun i => decide (i.val = 1)⟩

lemma coin_avg (F : Bool → ℝ) : coin.avg F = fairLog F := by
  unfold Law.avg coin
  dsimp only
  norm_num [fairLog,Fin.sum_univ_two]
  ring

def signBit (x : Bundle ms BitMean) : Bundle ms (Bool × BitMean) :=
  x.bind₂ coin (fun z flip => push ms (fun q => (flip,q)) z)

def H (W : Table p) (x : Bundle ms (Inputs p)) :=
  -rootValue (fun v => Real.log (extend W v)) x

theorem H_slot (W : Table p) (hw : ∀ t, 0 < W t) (i : Fin p)
    (x : Bundle ms (Inputs p)) (z : Bundle ms BitMean) :
    H W (pair (write i) x (signBit z)) = table ms (liftMap (other W hw i) x) z := by
  unfold H table liftMap signBit
  rw [root_pair,Law.map_avg]
  apply congrArg Neg.neg
  apply Law.congr
  intro l
  rw [Law.bind₂_avg]
  apply Law.congr
  intro b
  rw [coin_avg]
  apply congrArg fairLog
  funext flip
  rw [← zip_pair,zip_right,value_pair_push]
  rw [value_zip]
  apply congrArg (fun G => value ms G _)
  funext a
  exact congrArg Real.log (split_slot W hw i a.1 (reflect flip a.2))

def outgoing (W : Table p) (hw : ∀ t, 0 < W t) (i : Fin p)
    (x : Bundle ms (Inputs p)) : Bundle ms ℝ :=
  (liftMap (other W hw i) x).map (message ms)

theorem one_position (ho : ordered ms) (W : Table p) (hw : ∀ t, 0 < W t) (i : Fin p)
    (x : Bundle ms (Inputs p)) (z q : Bundle ms BitMean) :
    H W (pair (write i) x (signBit z)) - H W (pair (write i) x (signBit q)) =
      cost ms (outgoing W hw i x) z - cost ms (outgoing W hw i x) q := by
  rw [H_slot W hw,H_slot W hw]
  exact literal_difference ho _ _ _

end
end OddSpin.Boolean
