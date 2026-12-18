module
public import Incidence.CodedBits
public import OnePool.BinaryEntropy

@[expose] public section
open Selection Sockets Finset Filter Topology MeasureTheory OnePool Real
noncomputable section
namespace Codes.MET
variable {Y : Type} [DecidableEq Y] {k d m n : ℕ} {a b : ℝ}


abbrev State (k : ℕ) := Fin k → Belief

def checkBits (I : Finset (Fin k)) (x : State k) :=
  inputs x (fun p => hNat ((1 + ∏ i ∈ I, mag (p i))/2)) / log 2

theorem checkBits_eq (I : Finset (Fin k)) (x : State k) :
    checkBits I x = (log 2 - info I 1 x) / log 2 := by
  have hc : Continuous fun p => divFair (prediction I p) :=
    divFair_ct.comp (prediction_ct _)
  have he (p : Fin k → Bias) :
      hNat ((1 + ∏ i ∈ I, mag (p i))/2) = log 2 - divFair (prediction I p) :=
    fair_identity _
  simp only [checkBits,he,info,one_mul]
  rw [(inputs_mean x).sub (continuous_const (y := log 2)) hc,(inputs_mean x).const]

theorem empty_check (x : State k) : checkBits ∅ x = 0 := by
  simp [checkBits_eq,info,prediction,divFair_one,(inputs_mean x).const]

def checkLoss (I : Finset (Fin k)) (x : State k) :=
  (∑ i ∈ I, checkBits (I.erase i) x) - (I.card - (1:ℝ)) * checkBits I x

theorem check_identity (I : Finset (Fin k)) (x : State k)
    {q : Fin k → Bias} (hx : ∀ i, Bary (q i) (x i)) :
    penalty (hard I) x / log 2 = checkLoss I x := by
  have hi (i : Fin k) (h : i ∉ I) : known (q i) (message (hard I) x i) = info I 1 x := by
    rw [← hard_info]
    refine Eq.trans ((q i).eq (g:=fun _ => H (hard I) x) ?_) ((q i).const _)
    intro c
    apply congrArg (inputs x)
    funext p
    change hard I (fun W => phi (slice W p i c)) = hard I (fun W => phi (multi W p))
    rw [hard_apply,hard_apply]
    apply fair.eq
    intro y
    change phi ((joint (Function.update p i (Selection.atom c))).E (fun x => 1 + bit y * wordSign I x))
      = phi ((joint p).E (fun x => 1 + bit y * wordSign I x))
    simp only [Selection.Dist.add,Selection.Dist.const,
      Selection.Dist.left,predict]
    have he : prediction I (Function.update p i (Selection.atom c)) = prediction I p :=
      prod_congr rfl fun j hj => by rw [Function.update_of_ne (by rintro rfl; contradiction)]
    rw [he]
  have hsum : ∑ i, known (q i) (message (hard I) x i) =
      (∑ i ∈ I, info (I.erase i) 1 x) + ((k:ℝ) - I.card) * info I 1 x := by
    rw [← sum_add_sum_compl I]
    congr 1
    · exact sum_congr rfl fun _ hj => message_cost hj x _
    rw [sum_congr rfl (fun i (h : i ∈ Iᶜ) => hi i (mem_compl.mp h)),sum_const,
      nsmul_eq_mul,card_compl, Fintype.card_fin,Nat.cast_sub (card_finset_fin_le I)]
  rw [penalty_eq (hard_block I) hx,hard_known,hard_info,hsum,checkLoss]
  simp only [checkBits_eq,← sum_div,sum_sub_distrib,sum_const,nsmul_eq_mul]
  ring

variable (v : Fin k → Fin d) (w : Fin k → Fin m) (tag : Fin k → Y) (L : Fin d → Rate Bool)

def symbol (x : State k) (i : Fin k) : Rate Bool :=
  fun f => inputs x (fun p => soft (∏ j ∈ (atCheck w (w i)).erase i, mag (p j)) f)

def received (x : State k) (j : Fin k) := pick (routes tag j) (symbol w x)
def DE (x : State k) (i : Fin k) :=
  lawSum fair (routes tag i) fun j =>
    hole fair (L (v j)) (keepFor v (received w tag x) (v j)) j
def g (x : State k) (i : Fin d) :=
  remaining fair (L i ⋆ₛ stack (keepFor v (received w tag x) i)) / log 2

def potential (x : State k) :=
  ((∑ i, g v w tag L x i) - ∑ r, checkLoss (atCheck w r) x)/d

theorem received_eq (x : State k) :
    (graph v w tag L).received 1 x = received w tag x := by
  have he : (graph v w tag L).factors 1 x = symbol w x := by
    funext i
    simp only [Profile.factors,graph,sub_self,zero_smul,zero_add,one_smul]
    exact message_soft (check_mem.mpr rfl) _
  rw [Profile.received,he]
  rfl

theorem update (x : State k) : (graph v w tag L).step 1 x = DE v w tag L x := by
  unfold Profile.step Profile.without
  rw [received_eq]
  rfl

theorem objective (x : State k) {q : Fin k → Bias} (hx : ∀ i, Bary (q i) (x i)) :
    (graph v w tag L).uncertainty 1 x / log 2 = potential v w tag L x := by
  unfold Profile.uncertainty Profile.root
  rw [received_eq]
  simp only [potential,g,graph,Sockets.sites,one_mul,← check_identity _ _ hx,← sum_div]
  ring

