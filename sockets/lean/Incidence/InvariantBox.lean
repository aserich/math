module
public import Incidence.IntervalTree

@[expose] public section
open Sockets Selection OnePool Finset Filter Real Topology
noncomputable section
namespace Codes.BEC.AR4JA
open Codes.Density Codes.Density.Xor


def inside (x y : V) := (List.finRange 15).all fun j => Nat.ble (x j) (y j)
theorem inside_iff {x y : V} : inside x y = true ↔ point x ≤ point y := by
  simp [inside, Pi.le_def,point,List.all_eq_true,read_le]

def exhibits (e : ℕ) (l r : V) :=
  inside l r && inside l (step e false l) && inside (step e true r) r &&
  inside r (fun _ => Q) &&
  Nat.ble (3*Q^7 + 190000*Q^6) (totalQ e false l r)

theorem exhibits_f {e} (he : e ≤ Q) {l r : V} (h : exhibits e l r = true) :
    0.00000000019 ≤ F (readQ e) := by
  simp only [exhibits,Bool.and_eq_true_iff,inside_iff] at h
  obtain ⟨⟨⟨⟨hlr,hl⟩,hr⟩,hu⟩,hs⟩ := h
  have vl : Valid l := fun i => read_le.mp ((hlr i).trans (hu i))
  have vr : Valid r := fun i => read_le.mp (hu i)
  obtain ⟨x,hx,hf,hb⟩ := trapped v w (noise_mem (read_mem he)) (point_mem vl)
    (point_mem vr) hlr (hl.trans (step_box he vl).1) ((step_box he vr).2.trans hr)
  have heq : G (readQ e) x ≤ F (readQ e) := (formula (read_mem he)).1.2 ⟨x,hx,hf,rfl⟩
  have ha := Nat.le_of_ble_eq_true hs
  have h₁ : (3:ℝ) + 0.00000000019 ≤ (totalQ e false l r : ℝ) / (Q:ℝ)^7 := by
    rw [le_div_iff₀ (pow_pos denom 7)]
    refine le_trans (b := ((3*Q^7 + 190000*Q^6:ℕ):ℝ)) ?_ (Nat.cast_le.mpr ha)
    norm_num [Q]
  exact le_trans (le_of_add_le_add_left (h₁.trans (totals he vl vr hb.1 hb.2).1)) heq

def rightNoise : ℕ := 499730725299000
def start (i : Edge) : ℕ :=
  if v i = 1 then (if w i = 0 then 850000000000000 else 800000000000000)
  else 480000000000000

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem interval_valid : exhibits rightNoise (low rightNoise 120 start)
    (high rightNoise 120 (fun _ => Q)) = true := by decide +kernel

theorem positive_value : 0.00000000019 ≤ F (readQ rightNoise) :=
  exhibits_f (by decide) interval_valid

end Codes.BEC.AR4JA
