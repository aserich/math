module
public import Cycles.IsingSystem

@[expose] public section
namespace Cycles.Ising
noncomputable section
open Finset Real Graph
open scoped Classical

variable {G H : Graph} {S : Finset G.V} {T : Finset H.V} {R : G.V → H.V → Prop}

theorem factor_ext (a c : Factor G) (hd : diag G a = diag G c)
    (hs : src G a = src G c) (ht : dst G a = dst G c) : a = c := by
  rcases a with v|⟨b,e⟩ <;> rcases c with w|⟨k,f⟩ <;> try contradiction
  · exact congrArg Sum.inl hs
  cases b <;> cases k
  · rw [G.simple e f (Or.inl ⟨hs,ht⟩)]
  · have he := G.simple e f (Or.inr ⟨hs,ht⟩)
    subst f; exact (G.loopless e hs).elim
  · have he := G.simple e f (Or.inr ⟨ht,hs⟩)
    subst f; exact (G.loopless e ht).elim
  · rw [G.simple e f (Or.inl ⟨ht,hs⟩)]

abbrev Node (G : Graph) := G.V ⊕ Factor G

def link (G H : Graph) (R : G.V → H.V → Prop) : Node G → Node H → Prop
  | .inl v, .inl w => R v w
  | .inr a, .inr c => diag G a = diag H c ∧ R (src G a) (src H c) ∧ R (dst G a) (dst H c)
  | _, _ => False

variable {x x' : Node G} {y y' : Node H}

theorem rev (he : link G H R x y) : link H G (flip R) y x := by
  cases x <;> cases y <;> try exact False.elim he
  · exact he
  exact ⟨he.1.symm,he.2⟩

theorem uniq (m : Match S T R) (he : link G H R x y) (hf : link G H R x y') : y = y' := by
  cases x <;> cases y <;> cases y' <;> try exact False.elim he
  all_goals try exact False.elim hf
  · exact congrArg Sum.inl (m.uniq he hf)
  exact congrArg Sum.inr (factor_ext _ _ (he.1.symm.trans hf.1)
    (m.uniq he.2.1 hf.2.1) (m.uniq he.2.2 hf.2.2))

variable (M : Model)

theorem ports (m : Match S T R) (he : link G H R x y) (hf : link G H R x' y') (p : ℕ) :
    (system M G).net.arc x p x' ↔ (system M H).net.arc y p y' := by
  cases x <;> cases x' <;> cases y <;> cases y' <;> try exact False.elim he
  all_goals try exact False.elim hf
  all_goals try exact Iff.rfl
  case inl.inr.inl.inr i a j c =>
    change (∃ _ : p < 2, (if p = 0 then src G a else dst G a) = i) ↔
      (∃ _ : p < 2, (if p = 0 then src H c else dst H c) = j)
    have h : R (if p = 0 then src G a else dst G a) (if p = 0 then src H c else dst H c) := by
      split
      · exact hf.2.1
      · exact hf.2.2
    exact exists_congr fun _ => ⟨fun e => m.uniq (e ▸ h) he,fun e => m.inj (e ▸ h) he⟩

theorem moves (m : Match S T R) (he : link G H R x y) (hf : link G H R x' y') :
    (system M G).net.adj x x' ↔ (system M H).net.adj y y' :=
  exists_congr fun p => or_congr (ports M m he hf p) (ports M m hf he p)

def inside (G : Graph) (v : G.V) (r : ℕ) : Node G → Prop
  | .inl i => Near G.adjacent v r i
  | .inr a => Near G.adjacent v r (src G a) ∧ Near G.adjacent v r (dst G a)

theorem ends (a : Factor G) : src G a = dst G a ∨ G.adjacent (src G a) (dst G a) := by
  rcases a with v|⟨b,e⟩
  · exact Or.inl rfl
  cases b
  · exact adjacent_of_ends (hasEnd.left e) (hasEnd.right e)
  · exact adjacent_of_ends (hasEnd.right e) (hasEnd.left e)

variable {v : G.V} {w : H.V} {r k : ℕ}

theorem contained (hx : Near (system M G).net.adj (.inl v) k x) : inside G v k x := by
  induction hx with
  | self => exact Near.self _
  | @hop k a b _h ha ih =>
    cases a <;> cases b
    case inl.inl => simp [Network.adj,Network.arc] at ha
    case inr.inr => simp [Network.adj,Network.arc] at ha
    case inr.inl a i =>
      have hi := (incident M G i a).mp (Network.mem_incident.mpr
        (Network.mem_scope.mp (Network.adj_iff.mp ((system M G).net.adj_symm _ _ ha))))
      rcases hi with rfl|rfl
      · exact ih.1.mono (Nat.le_succ _)
      · exact ih.2.mono (Nat.le_succ _)
    case inl.inr i a =>
      change Near G.adjacent v k i at ih
      have hi := (incident M G i a).mp (Network.mem_incident.mpr
        (Network.mem_scope.mp (Network.adj_iff.mp ha)))
      have e := ends a
      rcases hi with rfl|rfl
      · refine ⟨ih.mono (Nat.le_succ _),?_⟩
        exact e.elim (fun h => h ▸ ih.mono (Nat.le_succ _)) ih.hop
      refine ⟨?_,ih.mono (Nat.le_succ _)⟩
      rcases e with he|⟨hne,f,h1,h2⟩
      · rw [he]; exact ih.mono (Nat.le_succ _)
      exact ih.hop ⟨hne.symm,f,h2,h1⟩

theorem linked (h : Isometry G.adjacent H.adjacent v w r R)
    (hk : k ≤ r) (hx : Near (system M G).net.adj (.inl v) k x) :
    ∃ y, link G H R x y := by
  have ha := contained M (hx.mono hk)
  rcases x with i|a|⟨b,e⟩
  · obtain ⟨j,hj⟩ := h.matched.fwd _ (mem_region.mpr ha)
    exact ⟨.inl j,hj⟩
  · obtain ⟨j,hj⟩ := h.matched.fwd _ (mem_region.mpr ha.1)
    exact ⟨.inr (.inl j),rfl,hj,hj⟩
  · cases b
    · obtain ⟨f,⟨h1,h2⟩|⟨h1,h2⟩⟩ := pair_exists (e := e) h ha.1 ha.2
      · exact ⟨.inr (.inr (false,f)),rfl,h1,h2⟩
      · exact ⟨.inr (.inr (true,f)),rfl,h1,h2⟩
    · obtain ⟨f,⟨h1,h2⟩|⟨h1,h2⟩⟩ := pair_exists (e := e) h ha.2 ha.1
      · exact ⟨.inr (.inr (true,f)),rfl,h2,h1⟩
      · exact ⟨.inr (.inr (false,f)),rfl,h2,h1⟩
theorem forward (h : Isometry G.adjacent H.adjacent v w r R)
    (hk : k ≤ r) (hx : Near (system M G).net.adj (.inl v) k x)
    (he : link G H R x y) : Near (system M H).net.adj (.inl w) k y := by
  induction hx generalizing y with
  | self =>
    have hy := uniq h.matched he (show link G H R (.inl v) (.inl w) from h.root)
    rw [hy]; exact .self _
  | hop ha hb ih =>
    obtain ⟨t,ht⟩ := linked M h (by omega) ha
    exact (ih (by omega) ht).hop ((moves M h.matched ht he).mp hb)

def liftRoot (x : Root) : System.Root 1 := ⟨system M x.graph,x.root⟩

theorem lift_iso (h : Isometry G.adjacent H.adjacent v w r R) :
    System.same r (liftRoot M ⟨G,v⟩) (liftRoot M ⟨H,w⟩) := by
  let Q := fun x y => link G H R x y ∧ Near (system M G).net.adj (.inl v) r x
  have hm : Match (region (system M G).net.adj (.inl v) r)
      (region (system M H).net.adj (.inl w) r) Q := by
    refine ⟨fun e => mem_region.mpr e.2,fun e => mem_region.mpr (forward M h le_rfl e.2 e.1),
      ?_,?_,fun e f => uniq h.matched.symm (rev e.1) (rev f.1),
      fun e f => uniq h.matched e.1 f.1⟩
    · intro x hx
      obtain ⟨y,e⟩ := linked M h le_rfl (mem_region.mp hx)
      exact ⟨y,e,mem_region.mp hx⟩
    · intro y hy
      obtain ⟨x,e⟩ := linked M h.symm le_rfl (mem_region.mp hy)
      exact ⟨x,rev e,forward M h.symm le_rfl (mem_region.mp hy) e⟩
  refine ⟨Q,⟨hm,⟨h.root,.self _⟩,fun e f => moves M h.matched e.1 f.1⟩,?_,
    fun e f => ports M h.matched e.1 f.1⟩
  intro x y he
  cases x <;> cases y
  · rfl
  · exact False.elim he.1
  · exact False.elim he.1
  exact congrArg some (congrArg (table M) he.1.1)

end
end Cycles.Ising
