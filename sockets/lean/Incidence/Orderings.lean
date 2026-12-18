import Positive
open Selection Sockets Finset Filter Real Topology
noncomputable section
namespace Codes.Simple
open scoped Classical
variable {X Y Z : Type} [Fintype X] {e : Deck (fun _ : X => ())}


def edge (v : X → Y) (w : X → Z) (a : Deck (fun _ : X => ())) (i : X) :=
  (w i,v (a.val i))

variable (v : X → Y) (w : X → Z)

def sameGraph (a : Deck (fun _ : X => ())) :=
  {b : Deck (fun _ : X => ()) // Function.Injective (edge v w b) ∧
    Set.range (edge v w b) = Set.range (edge v w a)}

noncomputable instance sameFinite (a : Deck (fun _ : X => ())) :
    Fintype (sameGraph v w a) := by
  unfold sameGraph
  infer_instance

def reorder (a : Deck (fun _ : X => ())) (g : Deck w × Deck v) : Deck (fun _ : X => ()) :=
  ⟨g.1.val.trans (a.val.trans g.2.val), fun _ => rfl⟩

omit [Fintype X] in
theorem edges_reordered (g : Deck w × Deck v) (i : X) :
    edge v w (reorder v w e g) i = edge v w e (g.1.val i) :=
  Prod.ext (keeps g.1 i).symm (keeps g.2 _)

def orderMap (h : Function.Injective (edge v w e)) (g : Deck w × Deck v) :
    sameGraph v w e := by
  refine ⟨reorder v w e g, ?_, ?_⟩
  · intro i j hij
    rw [edges_reordered,edges_reordered] at hij
    exact g.1.val.injective (h hij)
  · ext a
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨_,(edges_reordered _ _ _ _).symm⟩
    · rintro ⟨i,rfl⟩
      refine ⟨g.1.val.symm i,?_⟩
      rw [edges_reordered,Equiv.apply_symm_apply]

theorem order_bijective (h : Function.Injective (edge v w e)) :
    Function.Bijective (orderMap v w h) := by
  constructor
  · intro g r he
    have hu : reorder v w e g = reorder v w e r := congrArg Subtype.val he
    have hw : g.1 = r.1 := by
      apply deck_ext
      intro i
      apply h
      rw [← edges_reordered,← edges_reordered,hu]
    refine Prod.ext hw (deck_ext fun j => ?_)
    obtain ⟨x,rfl⟩ := e.val.surjective j
    obtain ⟨i,rfl⟩ := r.1.val.surjective x
    have hx := congrArg (fun z : Deck _ => z.val i) hu
    change g.2.val (e.val (g.1.val i)) = _ at hx
    rw [hw] at hx
    exact hx
  · rintro ⟨a,ha,hs⟩
    have sub (i : X) : ∃ j, edge v w e j = edge v w a i := by
      change edge v w a i ∈ Set.range (edge v w e)
      rw [← hs]
      exact ⟨i,rfl⟩
    choose f hf using sub
    have fi : Function.Injective f := by
      intro i j hij
      apply ha
      rw [← hf,← hf,hij]
    let r : Deck w := ⟨Equiv.ofBijective f ⟨fi,Finite.surjective_of_injective fi⟩,
      fun i => congrArg Prod.fst (hf i)⟩
    let t := r.val.trans e.val
    let q := t.symm.trans a.val
    have hq : q ∈ preserving v := by
      intro i
      obtain ⟨j,rfl⟩ := t.surjective i
      simp only [q,Equiv.trans_apply,Equiv.symm_apply_apply]
      exact (congrArg Prod.snd (hf j)).symm
    refine ⟨(r,⟨q,hq⟩),Subtype.ext (deck_ext fun i => ?_)⟩
    change a.val (t.symm (t i)) = a.val i
    rw [Equiv.symm_apply_apply]

/-- Every realizable simple labelled incidence graph has exactly this many
socket orderings, independently of its adjacencies. -/
theorem order_count (h : Function.Injective (edge v w e)) :
    Fintype.card (sameGraph v w e) = Fintype.card (Deck w) * Fintype.card (Deck v) := by
  rw [← Fintype.card_prod]
  exact (Fintype.card_congr (Equiv.ofBijective _ (order_bijective v w h))).symm


def ends {n k d : ℕ} (a : Fin k → Fin d) (i : Wire n k) : Fin n × Fin d :=
  (i.1,a i.2)

theorem one_pool_count {n k d m : ℕ} (a : Fin k → Fin d) (b : Fin k → Fin m)
    (u : Design n (fun _ : Fin k => ())) (hs : u ∈ simple (fun _ => ()) a b n) :
    Fintype.card (sameGraph (ends (n:=n) a) (ends b) u) =
      Fintype.card (Deck (ends (n:=n) b)) * Fintype.card (Deck (ends (n:=n) a)) := by
  apply order_count
  obtain ⟨_,hg⟩ := mem_filter.mp hs
  rintro ⟨i,r⟩ ⟨j,s⟩ he
  have hc : (i,b r) = (j,b s) := congrArg Prod.fst he
  obtain ⟨rfl,hb⟩ := Prod.mk.inj hc
  by_cases hv : r = s
  · rw [hv]
  exact (hg i r s hb hv (congrArg Prod.snd he)).elim
end Codes.Simple
