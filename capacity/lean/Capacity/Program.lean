module

public import Capacity.Gates

/-! A finite sequence of ternary Boolean instructions. The types ensure
that an instruction cannot address any register yet to be computed.
The same input and output addresses are used for every received word. -/
@[expose] public section
namespace Capacity
namespace Logic

inductive Source (I : Type) (n : ℕ) where
  | input (i : I)
  | bit (b : Bool)
  | reg (j : Fin n)

variable {I U O : Type} {n k : ℕ}

def Source.read (x : I → Bool) (r : Fin n → Bool) : Source I n → Bool
  | .input i => x i
  | .bit b => b
  | .reg j => r j

def Source.keep : Source I n → Source I (n+1)
  | .input i => .input i
  | .bit b => .bit b
  | .reg j => .reg j.succ

inductive Program (I : Type) : ℕ → Type where
  | start : Program I 0
  | step {n : ℕ} (p : Program I n) (i j k : Source I n)
      (op : Bool → Bool → Bool → Bool) : Program I (n+1)

namespace Program

def run (x : I → Bool) : {n : ℕ} → Program I n → Fin n → Bool
  | _, .start => Fin.elim0
  | _, .step p i j k op =>
      let r := run x p
      let v := op (i.read x r) (j.read x r) (k.read x r)
      Fin.cons v r

def signal (p : Program I n) (x : I → U → Bool) (i : Source I n) (u : U) : Bool :=
  let v := fun j ↦ x j u
  i.read v (p.run v)

def available (p : Program I n) (x : I → U → Bool) := Set.range (p.signal x)

theorem keep (p : Program I n) (x : I → U → Bool) (i j k : Source I n)
    (op : Bool → Bool → Bool → Bool) :
    p.available x ⊆ (p.step i j k op).available x := by
  rintro _ ⟨a,rfl⟩
  refine ⟨a.keep,funext fun u ↦ ?_⟩
  cases a <;> simp [signal,Source.keep,Source.read,run]

theorem latest (p : Program I n) (x : I → U → Bool) (i j k : Source I n)
    (op : Bool → Bool → Bool → Bool) :
    (fun u ↦ op (p.signal x i u) (p.signal x j u) (p.signal x k u)) ∈
      (p.step i j k op).available x := by
  exact ⟨.reg 0,rfl⟩

theorem known (p : Program I n) (x : I → U → Bool) {S : Wires U}
    (hs : S ⊆ p.available x) {f : U → Bool} (h : Known S f) : f ∈ p.available x := by
  rcases h with h | ⟨b,rfl⟩
  · exact hs h
  exact ⟨.bit b,rfl⟩

theorem emit (x : I → U → Bool) {S T : Wires U} (h : Gates S n T)
    (p : Program I k) (hs : S ⊆ p.available x) :
    ∃ (m : ℕ) (q : Program I m), m ≤ k+n ∧
      p.available x ⊆ q.available x ∧ T ⊆ q.available x := by
  induction h generalizing k with
  | copy a =>
    exact ⟨k,p,le_rfl,le_rfl,fun _ hf ↦ p.known x hs (a _ hf)⟩
  | gate a b c op =>
    obtain ⟨i,rfl⟩ := p.known x hs a
    obtain ⟨j,rfl⟩ := p.known x hs b
    obtain ⟨l,rfl⟩ := p.known x hs c
    exact ⟨_,p.step i j l op,le_rfl,p.keep x i j l op,Set.singleton_subset_iff.mpr
      (p.latest x i j l op)⟩
  | seq _ _ h₁ h₂ =>
    obtain ⟨_,q,hq,hp,ht⟩ := h₁ p hs
    obtain ⟨_,r,hr,hq',hv⟩ := h₂ q (Set.union_subset (hs.trans hp) ht)
    exact ⟨_,r,by omega,hp.trans hq',hv⟩
  | both _ _ h₁ h₂ =>
    obtain ⟨_,q,hq,hp,ht⟩ := h₁ p hs
    obtain ⟨_,r,hr,hq',hv⟩ := h₂ q (hs.trans hp)
    exact ⟨_,r,by omega,hp.trans hq',Set.union_subset (ht.trans hq') hv⟩
  | relax _ a b c ih =>
    obtain ⟨_,q,hq,hp,ht⟩ := ih p (a.trans hs)
    exact ⟨_,q,by omega,hp,b.trans ht⟩

end Program

structure Circuit (I O : Type) where
  length : ℕ
  code : Program I length
  output : O → Source I length

def Circuit.eval (c : Circuit I O) (v : I → Bool) : O → Bool :=
  let r := c.code.run v
  fun i ↦ (c.output i).read v r

theorem realize (x : I → U → Bool) (y : O → U → Bool)
    (h : Gates (Set.range x) n (Set.range y)) :
    ∃ c : Circuit I O, c.length ≤ n ∧ ∀ u i,c.eval (fun j ↦ x j u) i = y i u := by
  have hs : Set.range x ⊆ (.start : Program I 0).available x := by
    rintro _ ⟨i,rfl⟩
    exact ⟨.input i,rfl⟩
  obtain ⟨m,q,hq,_,ht⟩ := Program.emit x h .start hs
  choose out ho using fun i ↦ ht (Set.mem_range_self (f:=y) i)
  exact ⟨⟨m,q,out⟩,by simpa using hq,fun u i ↦ congrFun (ho i) u⟩

end Logic
end Capacity
