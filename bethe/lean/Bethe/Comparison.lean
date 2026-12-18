module
public import Bethe.RevealBound

@[expose] public section
namespace Bethe
noncomputable section
open Finset Real Graph
open scoped Classical

variable {w s c x y : ℝ}

theorem log_scale (hw : 0 ≤ w) (hs : 0 ≤ s) :
    log (1+exp s*w) ≤ log (1+w) + s := by
  have he : log (1+w)+s = log ((1+w)*exp s) := by
    rw [log_mul (by positivity) (exp_pos _).ne',log_exp]
  rw [he]; exact log_le_log (by positivity) (by linarith only [one_le_exp_iff.mpr hs])

theorem W_scale (hc : 0 < c) (hw : 0 ≤ w) (hs : 0 ≤ s) (i : Bool × Bool) :
    log (W c (exp s*w) i) ≤ log (W c w i) + s := by
  unfold W; split_ifs
  · exact log_scale hw hs
  · rw [mul_div_assoc]; exact log_scale (div_nonneg hw hc.le) hs
  exact le_add_of_nonneg_right hs

theorem K_scale (hc : 0 < c) (hw : 0 ≤ w) (hs : 0 ≤ s) (hx : UnitProb x) (hy : UnitProb y) :
    K c (exp s*w) x y ≤ K c w x y + s := by
  have h : L c (exp s*w) x y ≤ L c w x y + s := by
    apply csSup_le (values_ne _ _ hx hy)
    rintro _ ⟨p,hp,rfl⟩
    have he := p.mono (W_scale hc hw hs)
    rw [Dist.add,Dist.const] at he
    have h1 := edge_le hc hw hx hy hp
    unfold edgeTerm at *
    linarith only [he,h1]
  have hn := log_le_log (by positivity : 0 < 1+w)
    (add_le_add le_rfl (le_mul_of_one_le_left hw (one_le_exp_iff.mpr hs)))
  unfold K;linarith only [h,hn]

namespace Graph
variable {G : Graph} {A B F : Finset G.E} {e : G.E} {v u : G.V}
  {c : ℝ} {b : G.V → ℝ} {w : G.E → ℝ}


theorem degree_m {d : ℕ} (hd : G.bounded d) : G.m ≤ d * G.n := by
  have ht := G.edges_bound hd;have hp : 0 ≤ G.m := by unfold m;positivity
  linarith

theorem Z_mono (hc : 0 < c) (hw : 0 ≤ w) {b' : G.V → ℝ} {w' : G.E → ℝ}
    (hh : b ≤ b') (ht : w ≤ w') : G.Z c b w ≤ G.Z c b' w' := by
  apply sum_le_sum
  intro A _
  unfold weight
  refine mul_le_mul (prod_le_prod₀ (fun _ _ => hw _) (fun _ _ => ht _)) ?_
    (clusters_pos hc _ _).le (prod_nonneg (fun i _ => (hw i).trans (ht i)))
  exact prod_le_prod₀ (fun _ _ => by positivity)
    (fun _ _ => add_le_add (exp_le_exp.mpr (sum_le_sum (fun i _ => hh i))) le_rfl)

end Graph

namespace Model
variable {G : Graph} (M : Model G) {d : ℕ}

theorem tilt_pressure (hd : G.bounded d) (hs : 0 ≤ s) :
    M.pressure ≤ (M.tilt s hs).pressure + d*s := by
  have hz : G.Z M.c M.b M.w ≤ G.Z M.c (M.tilt s hs).b (M.tilt s hs).w :=
    Z_mono M.hc M.hw (fun _ => le_add_of_nonneg_right hs)
      (fun e => le_mul_of_one_le_left (M.hw e) (one_le_exp_iff.mpr hs))
  have ha := log_le_log (Z_pos M.hc _ M.hw) hz
  have hh : (∑ e, log (1+(M.tilt s hs).w e)) ≤ (∑ e, log (1+M.w e)) + G.m*s := by
    simpa only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] using!
      sum_le_sum (s:=univ) fun e _ => log_scale (M.hw e) hs
  change (_ - _) / G.n ≤ (log (G.Z M.c (M.tilt s hs).b (M.tilt s hs).w) - _) / G.n + _
  rw [div_le_iff₀ G.n_pos,add_mul,div_mul_cancel₀ _ G.n_pos.ne']
  linarith only [ha,hh,mul_le_mul_of_nonneg_right (degree_m hd) hs]

theorem tilt_bethe (hd : G.bounded d) (hs : 0 ≤ s) :
    (M.tilt s hs).bethe ≤ M.bethe + (1+d:ℝ)*s := by
  apply B_le M.hc
  intro p hp
  have he (e : G.E) : K M.c ((M.tilt s hs).w e) (p (G.left e)) (p (G.right e)) ≤
      K M.c (M.w e) (p (G.left e)) (p (G.right e)) + s :=
    K_scale M.hc (M.hw _) hs ((hp _).unit M.hc) ((hp _).unit M.hc)
  have hv (i : G.V) : site M.c ((M.tilt s hs).b i) (p i) ≤ site M.c (M.b i) (p i) + s := by
    change site M.c (M.b i+s) (p i) ≤ _
    unfold site;linarith only [mul_le_of_le_one_right hs (hp i).2]
  refine le_trans ?_ (add_le_add (le_B M.hc M.hb M.hw hp) le_rfl)
  have ha := sum_le_sum (s:=univ) fun e _ => he e
  have hh := sum_le_sum (s:=univ) fun i _ => hv i
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at ha hh
  rw [value,value,div_le_iff₀ G.n_pos,add_mul,div_mul_cancel₀ _ G.n_pos.ne']
  unfold bulk
  linarith only [ha,hh,mul_le_mul_of_nonneg_right (degree_m hd) hs]

end Model
end
end Bethe
