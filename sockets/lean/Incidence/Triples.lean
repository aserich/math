module
public import Incidence.BECMessage

@[expose] public section
open Real Selection Sockets OnePool MeasureTheory Finset Filter Topology
noncomputable section
namespace Codes.Density

open Stability
namespace Xor


abbrev Ends := Fin 3 → Belief
def place (lift : Bool) (i : Fin 3) : Selection.Dist (Fin 3) :=
  if lift then Selection.atom i else Selection.Dist.uniform _
def feed (lift : Bool) (x : Ends) (i : Fin 3) : Rate Bool :=
  pick (place lift i) (fun j => send 1 (x j))
def site (lift : Bool) (x : Ends) := remaining fair (stack (feed lift x))
def cavity (lift : Bool) (x : Ends) (i : Fin 3) :=
  out fair (stack (omitAt (feed lift x) i))
def step (lift : Bool) (x : Ends) (i : Fin 3) :=
  lawSum fair (place lift i) (cavity lift x)

def bethe (lift : Bool) (a b : Ends) :=
  (site lift b + site lift a - ∑ i, pairCost (a i) (b i))/(2*log 2)
def closed (lift : Bool) (a b : Ends) :=
  a = step lift b ∧ b = step lift a
def pooled (lift : Bool) (x : Ends) :=
  lift = false → ∀ i, x i = x 0

variable {lift : Bool} {a b : Ends}
theorem channels (lift : Bool) (x : Ends) (i) : Chan (feed lift x i) 2 :=
  pick_channel _ (by norm_num) (fun _ => send_chan _ _)

theorem one_less (lift : Bool) (x : Ends) (i : Fin 3) :
    site lift x = (place lift i).E fun j => pairCost (x j) (cavity lift x i) := by
  have hd := channels lift x
  have hr := stack_chan (by norm_num : (1:ℝ) ≤ 2) (omit_chan (by norm_num) hd i)
  rw [site,remaining,same_out (stack_chan (by norm_num) hd) (hr.both (hd i))
    (stack_split (by norm_num) hd i) fair,hr.tower (hd i) fair entropy_ct]
  let g (j : Fin 3) (p : Bias) := remaining p (send 1 (x j))
  have hh (p : Bias) :
      av (out p (feed lift x i)) entropy = (place lift i).E (fun j => g j p) := by
    rw [(hd i).out_test p entropy_ct]
    unfold feed pick
    refine (place lift i).eq fun j => ?_
    exact ((send_chan 1 (x j)).out_test p entropy_ct).symm
  simp_rw [hh]
  have hc (j) : Continuous (g j) := (av_ct entropy_ct).comp (send_chan _ _).out_ct
  unfold Selection.Dist.E
  rw [av_sum (f:=fun p j => place lift i j * g j p) univ
    (fun j _ => continuous_const.mul (hc j))]
  simp only [av_left]
  rfl

theorem pair_left (x y : Belief) : pairCost x y ≤ av x entropy :=
  hasSum_le (fun i => mul_le_of_le_one_right
    (mul_nonneg (coeff_pos i).le (sub_nonneg.mpr (moment_range x i).2))
    (sub_le_self _ (moment_range y i).1)) (pair_series x y) (entropy_series x)

theorem one_bit (x y : Belief) : av x entropy + av y entropy ≤ pairCost x y + log 2 :=
  hasSum_le (fun i => by
    linarith only [mul_nonneg (mul_nonneg (coeff_pos i).le (moment_range x i).1)
      (moment_range y i).1]) ((entropy_series x).add (entropy_series y))
        ((pair_series x y).add ones)

theorem average (lift : Bool) (x : Ends) :
    3 * site lift x ≤ ∑ i, av (x i) entropy := by
  have hu (i : Fin 3) : site lift x ≤ (place lift i).E (fun j => av (x j) entropy) := by
    rw [one_less lift x i]
    exact (place lift i).mono fun _ => pair_left _ _
  cases lift
  · have hn := hu 0
    simp [place,Selection.Dist.uniform_E] at hn
    linarith
  have hn := sum_le_sum (s:=univ) (fun i _ => hu i)
  simpa [place,Selection.Dist.atom_E] using hn

theorem ceiling (lift : Bool) (a b : Ends) : bethe lift a b ≤ 1/2 := by
  have hp := sum_le_sum (s:=univ) (fun i _ => pair_pos (a i) (b i))
  have hs := sum_le_sum (s:=univ) (fun i _ => one_bit (a i) (b i))
  simp only [sum_const_zero,sum_add_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hp hs
  rw [bethe,div_le_iff₀ (by positivity)]
  linarith [average lift a,average lift b]


theorem step_pool (lift : Bool) (x : Ends) : pooled lift (step lift x) := by
  intro hl i
  simp only [hl,step,place,Bool.false_eq_true,ite_false]

theorem triple_cut (L : Rate Bool) (i : Fin 3) :
    stack (omitAt (fun _ => L) i) = L ⋆ₛ L := by
  have he (f : Fin 3 → Rate Bool) : stack f = f 0 ⋆ₛ (f 1 ⋆ₛ f 2) := by
    simp only [stack_next,stack_nil,together_skip]
    rfl
  rw [he]
  fin_cases i <;> norm_num [omitAt,Function.update,Fin.ext_iff]

theorem constant_hole (x : Ends) (i : Fin 3) : cavity false x i = cavity false x 0 := by
  have he : feed false x = fun _ => feed false x 0 := by
    funext j
    rfl
  unfold cavity
  rw [he,triple_cut,triple_cut]

theorem step_exact (lift : Bool) (x : Ends) (i) : step lift x i = cavity lift x i := by
  refine av_ext fun f hf => ?_
  rw [step,lawSum_av _ _ _ hf]
  cases lift
  · simp_rw [constant_hole]
    exact (place false i).const _
  simp [place,Selection.Dist.atom_E]

theorem site_pair (ha : a = step lift b) (hb : b = step lift a) (i) :
    site lift b = pairCost (a i) (b i) := by
  have hc : cavity lift b i = a i := by rw [← step_exact,← ha]
  rw [one_less lift b i,hc,pair_comm]
  cases lift
  · have hu : pooled false b := hb.symm ▸ step_pool false a
    refine ((place false i).eq (g:=fun _ => pairCost (b i) (a i)) fun j => ?_).trans
      ((place false i).const _)
    rw [hu rfl j,hu rfl i]
  simp [place,Selection.Dist.atom_E]

theorem consistent (h : closed lift a b) :
    bethe lift a b = -pairCost (a 0) (b 0)/(2*log 2) := by
  have he (i) : pairCost (a i) (b i) = site lift b := (site_pair h.1 h.2 i).symm
  have hs : site lift a = site lift b := by rw [site_pair h.2 h.1 0,pair_comm,he]
  unfold bethe
  simp_rw [he,hs]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  ring

