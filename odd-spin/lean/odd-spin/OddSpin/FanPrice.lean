module
public import OddSpin.PowerTests

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # Exact finite-law site price at a given degree -/
open Set OneStep Real
variable {n : ℕ} {a m : ℝ} {G : ℝ × ℝ → ℝ}

def evalPair (G : ℝ × ℝ → ℝ) (W : Law Weight) :=
  W.avg (fun x => G (x.up,x.dn))

lemma finite_shift (a : ℝ) (q : Law Val) (hG : Continuous G) :
    Continuous (shiftPair a (toPM q) G) := by
  unfold shiftPair
  simp only [toPM_int,Law.avg,extendPair]
  fun_prop

lemma eval_fuse (ha : Tiny a) (m : ℝ) (q : Law Val) (G : ℝ × ℝ → ℝ) (W : Law Weight) :
    evalPair G (fuse [m] W (spray ha q)) = evalPair (shiftPair a (toPM q) G) W := by
  simp only [evalPair,fuse_node,Law.bind₂_avg]
  apply Law.congr
  intro i
  simp only [spray,Law.bind₂_avg,pairSign,coin_avg,shiftPair,toPM_int]
  have he (x : Weight) (b : Bool) (v : Val) :
      ((fuse [] x (added ha b v)).up,(fuse [] x (added ha b v)).dn) =
        (x.up*(1+a*(sign b*v.val)),x.dn*(1-a*(sign b*v.val))) := by
    rw [←added_up ha,←added_dn ha];rfl
  simp only [he]
  simp only [sign,one_mul,neg_one_mul,mul_neg,←sub_eq_add_neg,sub_neg_eq_add,extendPair]
  simp only [Law.avg,←mul_div_assoc,mul_add,←Finset.sum_div,Finset.sum_add_distrib]
  ring

lemma price_iteration (ha : Tiny a) (m : ℝ) (P : Plan)
    (n : ℕ) (hG : Continuous G) (hp : ∀ w : Fin n → Child, 0 < charge a G w) :
    (copiesOf ha (fan m P) n).avg (fun W => log (evalPair G W)) =
      ∫ w, log (charge a G w) ∂(iid (direct P) n).toMeasure := by
  induction n generalizing G with
  | zero =>
    simp [copiesOf,copies,Kernel.unit,evalPair,iid,charge,
      toll,bundlePair,OneStep.up,down,fair,OneStep.weight]
  | succ n ih =>
    rw [copiesOf,copies,fuse_node,Law.bind₂_avg,packet_fan]
    rw [Law.swap]
    rw [Law.map_avg,iid_head _ ((charge_cont a hG _).log (fun w => (hp w).ne'))]
    change _ = ∫ q, (∫ y, log (charge a G (push q y)) ∂(iid (direct P) n).toMeasure)
      ∂(toPM (P.map toPM)).toMeasure
    rw [toPM_int,Law.map_avg]
    apply Law.congr
    intro i
    have hh := finite_shift a (P.val i) hG
    have hpos (w : Fin n → Child) : 0 < charge a (shiftPair a (toPM (P.val i)) G) w := by
      rw [←charge_push a hG];exact hp _
    simp only [eval_fuse,charge_push a hG]
    rw [←ih hh hpos]
    unfold copiesOf;rw [packet_fan]

def logPower (a m : ℝ) (w : Fin n → Child) := log (charge a (terminalPower m) w)
def oneRevenue (a m : ℝ) (z : Directing) (n : ℕ) :=
  ∫ w, logPower a m w ∂(iid z n).toMeasure

lemma logPower_cont (h : OneStep.Small a m) (n : ℕ) : Continuous (logPower (n:=n) a m) :=
  (charge_cont a (terminal_cont h.interior.le) n).log
    (fun w => ((lower_pos n).trans_le (charge_mem h w).1).ne')

lemma oneRevenue_cont (h : OneStep.Small a m) (n : ℕ) :
    Continuous (fun z => oneRevenue a m z n) :=
  (ProbabilityMeasure.continuous_integral_continuousMap
    (⟨_,logPower_cont h n⟩ : C(Fin n → Child,ℝ))).comp
      (ProbabilityMeasure.continuous_pi.comp (continuous_pi fun _ => continuous_id))

lemma fan_price (ha : Tiny a) (hm : m ∈ Ioo (0:ℝ) 1) (P : Plan) (n : ℕ) :
    revenue (copiesOf ha (fan m P) n) = oneRevenue a m (direct P) n / m := by
  have he (W : Law Weight) : price [m] W = log (evalPair (terminalPower m) W)/m := by
    rw [price,free,ite_eq_right hm.1.ne',Layer.norm,evalPair]
    congr 2
    apply Law.congr
    intro i
    change _ = Kernel.mass (W.val i) ^ m
    rw [price,Real.rpow_def_of_pos (Kernel.mass_pos _),mul_comm]
  unfold oneRevenue logPower
  rw [←price_iteration ha m P n (terminal_cont hm.1.le)
    (fun w => (lower_pos _).trans_le (charge_mem (small_fan ha hm) w).1)]
  simp only [revenue,Law.avg,he,Finset.sum_div,←mul_div_assoc]


end
end OddSpin.Layer
