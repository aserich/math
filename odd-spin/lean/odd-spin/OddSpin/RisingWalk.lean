module
public import OddSpin.RisingHeat

@[expose] public section
open MeasureTheory Filter Topology
namespace OddSpin.Layer
noncomputable section
open OddSpin.Tree Kernel


/-! # An independent symmetric walk at each height -/

open Set Heat Real
variable {ms : List ℝ} {a c t x h : ℝ} {n : ℕ}

def signsLaw (h : ℝ) : ℕ → Law ℝ
  | 0 => Law.point 0
  | n+1 => (coin 1 1 one_pos one_pos h (-h)).bind₂ (signsLaw h n) (·+·)

lemma signsLaw_avg (h : ℝ) (n : ℕ) (f : ℝ → ℝ) :
    (signsLaw h n).avg f = walk h f n 0 := by
  induction n generalizing f with
  | zero => simp [signsLaw,walk]
  | succ n ih =>
    rw [signsLaw,Law.bind₂_avg,coin_avg,walk,toss]
    simp only [ih,walk_shift,add_zero,one_mul,zero_add]
    norm_num

lemma signsLaw_one (h : ℝ) (f : ℝ → ℝ) :
    (signsLaw h 1).avg f = (f h + f (-h))/2 := by simp [signsLaw_avg,walk,toss]

lemma signsLaw_step (h : ℝ) (n : ℕ) (f : ℝ → ℝ) :
    (signsLaw h (n+1)).avg f =
      (signsLaw h n).avg fun x => (signsLaw h 1).avg fun y => f (x+y) := by
  rw [signsLaw,Law.bind₂_avg,Law.swap]
  apply Law.congr
  intro i
  rw [coin_avg,signsLaw_one]
  simp only [one_mul,add_comm h _,add_comm (-h) _]
  norm_num

def stepSize (a : ℝ) (q : Coeff) := a*√q.val
def offset (h : ℝ) := log (cosh h)
def exponential (x b : ℝ) : Weight where
  up := exp (x-b)
  dn := exp (-x-b)
  pos_up := exp_pos _
  pos_dn := exp_pos _

lemma exponential_add (x y b d : ℝ) :
    fuse [] (exponential x b) (exponential y d) = exponential (x+y) (b+d) := by
  unfold exponential; rw [fuse]
  simp only [←exp_add]
  ring_nf

lemma exponential_zero : exponential 0 0 = Kernel.unit [] := by
  simp [exponential,Kernel.unit]

lemma exponential_cost (x b : ℝ) :
    price [] (exponential x b) = log (cosh x)-b := by
  rw [price]
  have he : Kernel.mass (exponential x b) = cosh x / exp b := by
    simp only [Kernel.mass,exponential,exp_sub,cosh_eq]
    ring
  rw [he,log_div (cosh_pos _).ne' (exp_pos _).ne',log_exp]

def Rises.chain (a : ℝ) (n : ℕ) : {ms : List ℝ} → Rises ms → ℝ → ℝ → Hier ms
  | _,.nil,x,b => exponential x b
  | _,.push _ q s,x,b =>
    (signsLaw (stepSize a q) n).map
      (fun z => s.chain a n (x+z) (b+n*offset (stepSize a q)))

lemma Rises.zero_chain (s : Rises ms) (a : ℝ) : s.chain a 0 0 0 = Kernel.unit ms := by
  induction s with
  | nil => exact exponential_zero
  | push m q s ih =>
    rw [chain,unit_node]
    apply Law.eq (by simp) (by simp)
    simp [signsLaw,ih]

lemma Rises.chain_step (s : Rises ms) (a : ℝ) (n : ℕ) (x y b d : ℝ) :
    fuse ms (s.chain a n x b) (s.chain a 1 y d) = s.chain a (n+1) (x+y) (b+d) := by
  induction s generalizing x y b d with
  | nil => exact exponential_add ..
  | @push m q ms s ih =>
    simp only [chain,fuse_node]
    apply Law.eq (by simp) (by simp)
    intro g
    simp only [Law.map_avg,Law.bind₂_avg,ih,signsLaw_step (stepSize a q) n]
    apply Law.congr
    intro i
    apply Law.congr
    intro j
    push_cast
    ring_nf

lemma Rises.chain_copies (s : Rises ms) (a : ℝ) (n : ℕ) :
    copies ms (s.chain a 1 0 0) n = s.chain a n 0 0 := by
  induction n with
  | zero => exact (s.zero_chain a).symm
  | succ n ih => rw [copies,ih,s.chain_step]; simp


end
end OddSpin.Layer
