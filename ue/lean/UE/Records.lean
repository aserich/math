module
public import UE.Code

@[expose] public section
namespace UE
open Real Finset Fintype
noncomputable section

/-! The protocol can be arbitrary deterministic updates separated by each
    use of the wiring. The price algorithm is one instance. -/
variable {R S P B : Type}

/-- g carries clause slots to variable sockets. At time t, p is sent
    from the socket side, then the replies are sent from the slot side. -/
structure Protocol (R S P B : Type) where
  start : S → P
  reply : ℕ → (R → P) → R → B
  step : ℕ → (S → P) → (S → B) → S → P

namespace Protocol
variable (a : Protocol R S P B)

def prices (g : R ≃ S) : ℕ → S → P
  | 0 => a.start
  | t+1 => let p := prices g t
           a.step t p (a.reply t (p ∘ g) ∘ g.symm)

def sent (g : R ≃ S) (t : ℕ) : R → P := a.prices g t ∘ g
def votes (g : R ≃ S) (t : ℕ) := a.reply t (a.sent g t)
def received (g : R ≃ S) (t : ℕ) : S → B := a.votes g t ∘ g.symm

def agrees (g f : R ≃ S) (T : ℕ) : Prop :=
  ∀ t, t < T → ∀ r, a.prices g t (f r) = a.sent g t r ∧
                         a.received g t (f r) = a.votes g t r

def sameLists (g f : R ≃ S) (T : ℕ) : Prop :=
  ∀ t, t < T → a.prices f t = a.prices g t ∧ a.received f t = a.received g t ∧
              a.sent f t = a.sent g t ∧ a.votes f t = a.votes g t

theorem vote_agrees {f g : R ≃ S} {T t : ℕ}
    (h : a.agrees g f T) (ht : t < T) (he : a.prices f t = a.prices g t) :
    a.received f t = a.received g t ∧ a.sent f t = a.sent g t ∧ a.votes f t = a.votes g t := by
  have hs : a.sent f t = a.sent g t := by
    funext r
    change a.prices f t (f r) = _
    rw [he]
    exact (h t ht r).1
  have hv : a.votes f t = a.votes g t := by rw [votes, votes, hs]
  refine ⟨?_, hs, hv⟩
  funext s
  obtain ⟨r,rfl⟩ := f.surjective s
  change a.votes f t (f.symm (f r)) = _
  rw [f.symm_apply_apply, hv]
  exact (h t ht r).2.symm

theorem step_agrees {f g : R ≃ S} {T : ℕ}
    (h : a.agrees g f T) (t : ℕ) (ht : t ≤ T) :
    a.prices f t = a.prices g t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have ht' : t < T := ht
    have hh := ih (le_of_lt ht')
    change a.step t (a.prices f t) (a.received f t) = a.step t (a.prices g t) (a.received g t)
    rw [hh, (a.vote_agrees h ht' hh).1]

/-- The fiber of the entire record is exactly all compatible bijections. -/
theorem record_fiber (g f : R ≃ S) (T : ℕ) :
    a.sameLists g f T ↔ a.agrees g f T := by
  constructor
  · intro h t ht r
    obtain ⟨hp, hr, hs, hv⟩ := h t ht
    rw [← hp, ← hr, ← hs, ← hv]
    exact ⟨rfl, by simp [received]⟩
  · intro h t ht
    have hp := a.step_agrees h t (le_of_lt ht)
    exact ⟨hp, a.vote_agrees h ht hp⟩

end Protocol

end
end UE

