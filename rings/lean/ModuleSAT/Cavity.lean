module
public import ModuleSAT.Exchange

@[expose] public section
namespace ModuleSAT
open Real Finset Filter Topology
noncomputable section

variable {G F V : Type} [AddCommGroup G] [AddCommGroup F] [AddCommGroup V]
  [Finite G] [Finite F] [Finite V] {n m k l d j z : ℕ} {a b c s t u ε δ : ℝ}
  {μ ν ξ : Law G} {w : Marks G F k} {a₁ : Mark G F k} {U U' W : Fin k → AddSubgroup G}
  {C S T : AddSubgroup G} {i : Fin k} {x y : Rate G}
  {L M : Kernel G n} {P Q : Ensemble G n} {R : Row G F k n} {v : Fin k → Fin n} {p : Fin n} {u : List (AddSubgroup G)}
  {K K' : Kernel G (n+1)} {A A' : Ensemble G (n+1)}

variable [NeZero n]
  {f g : Law G → ℝ}

/-- Expected empirical statistic and expected log kernel under pin smoothing.
    At n = 0 choose a harmless extension for limits over the natural numbers. -/
def view (w : Marks G F k) (n m d : ℕ) (f : Law G → ℝ) :=
  if h : 0 < n then
    letI : NeZero n := ⟨h.ne'⟩
    (yard w n m d).E (fun L => f (empirical L))
  else f (point ⊤)

def volume (w : Marks G F k) (n m d : ℕ) :=
  if h : 0 < n then
    letI : NeZero n := ⟨h.ne'⟩
    (yard w n m d).E hsize
  else 0

theorem view_eq (w : Marks G F k) (m d : ℕ) (f : Law G → ℝ) :
    view w n m d f = (yard w n m d).E (fun L => f (empirical L)) := by
  rw [view,dite_eq_left (NeZero.pos n)]

theorem volume_eq (w : Marks G F k) (m d : ℕ) :
    volume w n m d = (yard w n m d).E hsize := by
  rw [volume,dite_eq_left (NeZero.pos n)]

def alive (S : AddSubgroup G) (μ : Law G) := μ.E (above S)
def localSize (μ : Law G) := μ.E hsize

theorem local_tame : Tame (localSize (G := G)) (log (Nat.card G)) :=
  Tame.test hsize (group_nn G) fun U => (abs_of_nonneg (hsize_nonneg U)).le.trans
    ((hsize_mono le_top).trans_eq hsize_top)

theorem alive_tame (S : AddSubgroup G) : Tame (alive S) 1 :=
  Tame.test _ zero_le_one fun _ => (abs_of_nonneg (mask_nn _)).le.trans (mask_le _)

def testError (G : Type) [AddCommGroup G] [Finite G] (n k m d : ℕ) (a t : ℝ) :=
  a * (2/(n+1:ℝ)) + d * (qn n * (2*a)) +
    m * signalError G n k d (2*a*(1+t*(k*(k+1:ℝ))))

theorem cavity_test (w : Marks G F k) (hn : k ≤ n+1) (hf : Tame f a)
    (d m : ℕ) (S : AddSubgroup G) (ht : m * qn n ≤ t) :
    |view w (n+1) m d (fun μ => f μ * alive S μ) -
      view w n m d (transfer w n S f m)| ≤ testError G n k m d a t := by
  have he := hybrid_signal (n := n) w m d hf S
  unfold root at he
  rw [exchange (yard_symm w m d)] at he
  rw [view_eq,view_eq]
  exact (abs_sub_le _ _ _).trans (add_le_add he (transfer_signal w hn hf d m S ht))

theorem cavity_stable (w : Marks G F k) (hn : k ≤ n+1) (hf : Tame f a)
    (d m : ℕ) (ht : m * qn n ≤ t) :
    |view w (n+1) m d f - view w n m d f| ≤ testError G n k m d a t := by
  have he := cavity_test w hn hf d m ⊥ ht
  have h1 : (fun μ => f μ * alive ⊥ μ) = f := by funext μ; unfold alive above; simp [mask]
  have h2 : transfer w n ⊥ f m = f := by funext μ; simp [transfer,satFactor_bot]
  rwa [h1,h2] at he

omit [NeZero n] in
theorem root_mean (w : Marks G F k) (m d : ℕ) :
    (yard w (n+1) m d).E (fun K => hsize (root K)) = view w (n+1) m d localSize := by
  rw [view_eq]
  unfold localSize root
  simpa only [one_mul] using exchange (yard_symm (n := n+1) w m d) 0 (fun _ => 1) hsize

theorem root_mean_gap (w : Marks G F k) (m d : ℕ) :
    |(hybrid w n d m 0).E (fun K => hsize (root K)) - view w (n+1) m d localSize| ≤
      d * (qn n * log (Nat.card G)) := by
  rw [hybrid_end,← root_mean,yard,abs_sub_comm]
  apply old_new_pin _ (group_nn G)
  intro K i j
  have hh (L : Kernel G (n+1)) :
      hsize (root L) ≤ log (Nat.card G) := (hsize_mono le_top).trans_eq hsize_top
  rw [abs_le]
  constructor <;> linarith [hh (K ⊓ unaryCut G i),hh (K ⊓ unaryCut G j),
    hsize_nonneg (root (K ⊓ unaryCut G i)),hsize_nonneg (root (K ⊓ unaryCut G j))]

theorem cavity_volume (w : Marks G F k) (m d : ℕ) :
    |volume w (n+1) m d - volume w n m d - view w (n+1) m d localSize -
      m * qn n * view w n m d (react w)| ≤
      m * rankError G F n k d m + 2 * (d * (qn n * log (Nat.card G))) := by
  have he := transfer_frozen w n d m
  have hf := hybrid_rank (n := n) w m d
  have hg := root_mean_gap (n := n) w m d
  have hh : (hybrid w n d m 0).E hsize =
      (hybrid w n d m 0).E (fun K => hsize (frozen K)) +
      (hybrid w n d m 0).E (fun K => hsize (root K)) := by
    rw [← Dist.add]
    exact Dist.eq _ frozen_size
  rw [hh] at hf
  rw [volume_eq,volume_eq,view_eq w (n := n),abs_le]
  constructor <;> linarith [(abs_le.mp he).1,(abs_le.mp he).2,(abs_le.mp hf).1,(abs_le.mp hf).2,
    (abs_le.mp hg).1,(abs_le.mp hg).2]

end
end ModuleSAT

