module
public import ModuleSAT.Hybrid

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

theorem satFactor_bot (w : Marks G F k) (n : ℕ) (μ : Law G) :
    satFactor w ⊥ n μ = 1 := by simp [satFactor,hazards,charge,hit,mask]

theorem signal_bot (f : Law G → ℝ) :
    (signal ⊥ f : Rate (Config G (n+1))) = (fun K => f (seen K)) := by
  funext K
  simp [signal,above,mask]

theorem hybrid_stable (w : Marks G F k) (hf : Tame f a) (d m l : ℕ) :
    |(hybrid w n d m l).E (fun K => f (seen K)) -
      (hybrid w n d 0 (m+l)).E (fun K => f (seen K))| ≤ m * signalError G n k d a := by
  induction m generalizing l with
  | zero => simp
  | succ m ih =>
    have hh := signal_step w (blend w n m l) d hf ⊥
    simp only [satFactor_bot,mul_one,signal_bot] at hh
    rw [Nat.cast_succ,Nat.succ_add,add_mul,one_mul,add_comm (_*_)]
    refine (abs_sub_le _ ((hybrid w n d m (l+1)).E fun K => f (seen K)) _).trans
      (add_le_add ?_ (ih (l+1)))
    rw [hybrid,hybrid,blend_new,blend_old]
    exact hh

def yard (w : Marks G F k) (n : ℕ) [NeZero n] (m d : ℕ) :=
  smooth (copies (rowCut w n) m) d

theorem hybrid_start (w : Marks G F k) (d m : ℕ) :
    hybrid w n d 0 m = wide (yard w n m d) := by
  rw [hybrid,blend_start,oldPins_wide,yard]

theorem hybrid_end (w : Marks G F k) (d m : ℕ) :
    hybrid w n d m 0 = oldPins (copies (rowCut w (n+1)) m) d := by
  rw [hybrid,blend_finish]

theorem transfer_signal (w : Marks G F k) (hn : k ≤ n+1) (hf : Tame f a)
    (d m : ℕ) (S : AddSubgroup G) (ht : m * qn n ≤ t) :
    |(hybrid w n d m 0).E (signal S f) -
      (yard w n m d).E (fun L => f (empirical L) * satFactor w S n (empirical L) ^ m)| ≤
      m * signalError G n k d (2*a*(1+t*(k*(k+1:ℝ)))) := by
  have he := hybrid_test w hn hf d S m 0 0 (by simpa using ht)
  rw [Nat.add_zero m,Nat.zero_add m,hybrid_start,wide_E] at he
  have hh : transfer w n S f 0 = f := by funext μ; simp [transfer]
  rw [hh] at he
  simpa only [signal,seen,transfer,root_widen,down_widen,above,keep le_top,mul_one] using he

def rateA (F : Type) [AddCommGroup F] [Finite F] (k : ℕ) :=
  k * log (Nat.card F) * (k+1:ℝ)

def rankError (G F : Type) [AddCommGroup G] [AddCommGroup F] [Finite G] [Finite F]
    (n k d m : ℕ) :=
  freezeError G F n k d +
    qn n * (stick (rateA F k) * budget G k d + m * signalError G n k d (rateA F k))

theorem react_avg (w : Marks G F k) (d j l m : ℕ) (hm : j + (l+1) = m) :
    |(hybrid w n d j l).E (fun K => react w (seen K)) -
      (yard w n m d).E (fun L => react w (empirical L))| ≤
      stick (rateA F k) * budget G k d + m * signalError G n k d (rateA F k) := by
  have he := signal_avg w (blend w n j l) d (react_tame w) ⊥
  rw [signal_bot,abs_sub_comm] at he
  have hu := hybrid_stable (n := n) w (react_tame w) d j (l+1)
  rw [hm,hybrid_start,wide_E] at hu
  simp only [seen,down_widen] at hu
  refine (abs_sub_le _ ((hybrid w n d j (l+1)).E fun K => react w (seen K)) _).trans
    (add_le_add ?_ (hu.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega))
      (signalError_nn _ _ _ _ (react_tame w).nn))))
  rw [hybrid,hybrid,blend_old]
  exact he

theorem transfer_frozen (w : Marks G F k) (n : ℕ) [NeZero n] (d m : ℕ) :
    |(hybrid w n d m 0).E (fun K => hsize (frozen K)) - (yard w n m d).E hsize -
      m * qn n * (yard w n m d).E (fun L => react w (empirical L))| ≤
      m * rankError G F n k d m := by
  suffices hh : ∀ i j : ℕ, i+j=m →
      |(hybrid w n d i j).E (fun K => hsize (frozen K)) - (yard w n m d).E hsize -
        i * qn n * (yard w n m d).E (fun L => react w (empirical L))| ≤
        i * rankError G F n k d m from hh m 0 (by omega)
  intro i
  induction i with
  | zero =>
    intro j h
    rw [Nat.zero_add] at h
    subst j
    simp [hybrid_start,wide_E]
  | succ i ih =>
    intro j h
    have hm : i + (j+1) = m := by omega
    have hb := react_avg (n := n) w d i j m hm
    have ht := frozen_step w (blend w n i j) d
    have hi := ih (j+1) hm
    rw [hybrid,blend_new,Nat.cast_succ]
    rw [hybrid,blend_old] at hi
    unfold oldStep newStep at ht
    unfold hybrid at hb
    unfold rankError at hi ⊢
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp ht).1,(abs_le.mp ht).2,(abs_le.mp hi).1,(abs_le.mp hi).2,
      mul_le_mul_of_nonneg_left (abs_le.mp hb).1 (qn_pos n).le,
      mul_le_mul_of_nonneg_left (abs_le.mp hb).2 (qn_pos n).le]

end
end ModuleSAT

