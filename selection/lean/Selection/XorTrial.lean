module
public import Selection.XorModel

@[expose] public section
namespace Selection.Xor
open Real Finset MeasureTheory Filter Topology
noncomputable section

def mark (a : ℝ) (i : Bool) (x : Bits) := if i = x.2 then 1+a else 1-a

theorem report (a : ℝ) (i : Bool) :
    source a (oneBit i) = 1 ∧ target a (oneBit i) = mark a i := by
  constructor
  · funext x
    rw [source,oneBit,Dist.prod_E,Dist.atom_E,Dist.uniform_E,Fintype.sum_bool]
    cases x.1 <;> norm_num
  funext y
  simp [target,oneBit,Dist.prod_E,Dist.atom_E,mark]
  exact (Dist.uniform Bool).const _

theorem mark_mean (a : ℝ) (i j : Bool) : (oneBit i).E (mark a j) = 1 := by
  rw [oneBit,Dist.prod_E,Dist.atom_E,Dist.uniform_E,Fintype.sum_bool]
  cases j <;> norm_num [mark]

theorem intensity (a t : ℝ) {f : (Bits → ℝ) → ℝ} (hf : Continuous f) :
    messages t (W a) trial f = t * (f 1 + (f (mark a true) + f (mark a false))/2) := by
  have h : Continuous (source a) := continuous_pi fun _ =>
    Dist.continuous_E continuous_id fun _ => continuous_const
  have g : Continuous (target a) := continuous_pi fun _ =>
    Dist.continuous_E continuous_id fun _ => continuous_const
  rw [incoming,trial_eval (f := fun p => f (source a p)) (hf.comp h),trial_eval (f := fun p => f (target a p)) (hf.comp g)]
  simp only [(report a _).1,(report a _).2]
  ring

theorem absent (a t : ℝ) : drift (messages t (W a) trial) = 1 := by
  funext x
  rw [drift,intensity a t (f := fun v => 1 - v x) (continuous_const.sub (continuous_apply x))]
  unfold mark
  cases x.2 <;> norm_num

theorem free_edge (a : ℝ) : energy (W a) trial = 0 := by
  simp only [energy,batch]
  have h (p : Dist Bits) : Continuous (fun q : Dist Bits => phi (p.E (source a q))) :=
    phi_ct.comp (Dist.continuous_E continuous_const fun _ =>
      Dist.continuous_E continuous_id fun _ => continuous_const)
  have he (p : Dist Bits) : av trial (fun q => phi (p.E (source a q))) = 0 := by
    rw [trial_eval (h p),(report a true).1,(report a false).1]
    change (phi (p.E fun _ => 1) + phi (p.E fun _ => 1))/2 = _
    simp [phi]
  simp only [pair_formula,Fin.cons_zero]
  change av trial (fun p => av trial (fun q => phi (p.E (source a q)))) = 0
  simp only [he,av_const]

end
end Selection.Xor

