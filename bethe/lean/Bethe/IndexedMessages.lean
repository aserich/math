module
public import Bethe.RawUniqueness
public import Bethe.GWFactors

@[expose] public section
namespace Bethe.Net
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c W : ℝ} {a b : Net c W} {i j k p : ℕ}


variable {L M : Law c W} {t d : ℝ} {E : Set (Root c W)}

/-- Nonnegative message equations with field b+t. -/
def obeyAt (a : Net c W) (t : ℝ) (i : ℕ) :=
  a.x i = spin c (a.total i + t) ∧ ∀ j ∈ a.near i, 0 ≤ a.u i j ∧
    a.u i j = a.b i + t + ∑ k ∈ (a.near i).erase j, a.receive i k

theorem obeyAt_iff : a.obeyAt t i ↔ a.x i = spin c (a.total i + t) ∧
    ∀ j ∈ a.near i, 0 ≤ a.u i j ∧ a.u i j + a.receive i j = a.total i + t := by
  unfold obeyAt total
  refine and_congr_right fun _ => forall_congr' fun j => forall_congr' fun hj => ?_
  refine and_congr_right fun _ => ?_
  rw [← sum_erase_add _ (a.receive i) hj,add_right_comm (a.b i) _ t,← add_assoc,add_left_inj]

theorem mobeyAt (i : ℕ) : MeasurableSet {a : Net c W | a.obeyAt t i} := by
  simp only [obeyAt_iff]
  have h := (mtotal (c:=c) (W:=W) i).add_const t
  refine (measurableSet_eq_fun (mx i) (h.exp.div (h.exp.add measurable_const))).inter
    (ms_all fun j => ?_)
  exact ((measurableSet_mem_finset j).preimage (mnear i)).imp
    ((measurableSet_le measurable_const (mu i j)).inter
      (measurableSet_eq_fun ((mu i j).add (mreceive i j)) h))

def solutionAt (t : ℝ) (r : Root c W) := ∀ j, r.1.Reach r.2 j → r.1.obeyAt t j

theorem msolutionAt : MeasurableSet {r : Root c W | solutionAt t r} := by
  have he : {r : Root c W | solutionAt t r} =
      {r : Root c W | ∀ i j, r.2 = i → r.1.Reach i j → r.1.obeyAt t j} := by
    ext r
    exact ⟨fun h i j e => e ▸ h j, fun h j => h _ j rfl⟩
  rw [he]
  exact ms_all fun i => ms_all fun j =>
    (measurableSet_eq_fun measurable_snd measurable_const).imp
      (((mreach i j).preimage measurable_fst).imp ((mobeyAt j).preimage measurable_fst))

def Law.BPAt (L : Law c W) (t : ℝ) := ∀ᵐ r ∂L.μ, solutionAt t r

theorem Law.BPAt_zero : L.BPAt 0 ↔ L.BP := by
  simp only [BPAt,BP,solutionAt,solution,obeyAt,obey,add_zero]

/-- At each edge the two endpoint marginals determine both messages. -/
theorem recover (hc : 0 < c) (hi : a.obeyAt t i) (hj : a.obeyAt t j) (he : j ∈ a.near i) :
    logOdds c (send c (a.w i j) (a.x i) (a.x j)) = a.u i j := by
  obtain ⟨hi',hu⟩ := obeyAt_iff.mp hi
  obtain ⟨hj',hv⟩ := obeyAt_iff.mp hj
  rw [hi',hj',← (hu j he).2,← (hv i (a.sym i j he)).2,receive,receive,← a.flip _ _ he,
    send_eq hc (a.hw _ _).1 (GW.pair_fit hc (a.hw _ _).1 _ _),odds_spin hc]

/-- Here invariant events see both the site marks and every directed
message in the component of the root. -/
def FullEvent (E : Set (Root c W)) :=
  ∀ {a b : Net c W} (e : Iso a b), ∀ i ∈ e.dom, ((a,i) ∈ E ↔ (b,e.e i) ∈ E)

theorem Assign.pull_full (X : Assign c W) (hc : 0 < c) (he : FullEvent E) :
    RootEvent hc (X.decorate ⁻¹' E) := by
  intro a b e i hi
  have hh (j : ℕ) (hj : j ∈ e.dom) : X.val a j = X.val b (e.e j) := by
    refine X.agree fun P r => ?_
    exact (same_code (a:=a) (b:=plain hc a) rfl rfl rfl P r j).trans
      ((e.code_eq P r hj).trans (same_code (a:=plain hc b) (b:=b) rfl rfl rfl P r _))
  have hu : ∀ i ∈ e.dom, ∀ j ∈ a.near i, (X.put a).u i j = (X.put b).u (e.e i) (e.e j) := by
    intro k hk j hj
    change logOdds c (send c (a.w k j) (X.val a k) (X.val a j)) =
      logOdds c (send c (b.w (e.e k) (e.e j)) (X.val b (e.e k)) (X.val b (e.e j)))
    have hw : a.w k j = b.w (e.e k) (e.e j) := e.weight k hk j hj
    rw [hw,hh k hk,hh j (e.closed k hk j hj)]
  let g : Iso (X.put a) (X.put b) :=
    ⟨e.dom,e.e,e.inj,e.closed,e.adj,e.field,hh,e.weight,hu⟩
  exact he g i hi

theorem Recorded.pull_full {X : Assign c W} (hr : Recorded L X) (hc : 0 < c)
    (hs : L.BPAt t) (he : FullEvent E) : L.μ E = L.μ (X.decorate ⁻¹' E) := by
  apply measure_congr
  filter_upwards [hr,hs] with r h hp
  have hu : ∀ i, r.1.Reach r.2 i → ∀ j ∈ r.1.near i, r.1.u i j = (X.put r.1).u i j := by
    intro i hi j hj
    have hh := Relation.ReflTransGen.tail hi hj
    change _ = logOdds c (send c (r.1.w i j) (X.val r.1 i) (X.val r.1 j))
    rw [← h i hi,← h j hh]
    exact (recover hc (hp _ hi) (hp _ hh) hj).symm
  let g : Iso r.1 (X.put r.1) :=
    ⟨{j | r.1.Reach r.2 j},id,Function.injective_id.injOn,
      fun _ hi _ hj => Relation.ReflTransGen.tail hi hj,fun _ _ => image_id,fun _ _ => rfl,
      h,fun _ _ _ _ => rfl,hu⟩
  exact he g _ Relation.ReflTransGen.refl

/-- At differentiability the full joint law, including *directed*
messages of every nonnegative optimizing BP solution, is unique. -/
theorem Law.unique_messages (hc : 0 < c) (ht : 0 < t) (hd : HasDerivAt L.curve d t)
    (h : L.Same M) (hL : L.tilted t = (L.curve t : EReal))
    (hM : M.tilted t = (L.curve t : EReal)) (hl : L.BPAt t) (hn : M.BPAt t)
    (hm : MeasurableSet E) (he : FullEvent E) : L.μ E = M.μ E := by
  obtain ⟨X,hX⟩ := L.unique_assignment hc ht hd
  have ha := hX L ((L.same_iff L).mpr (.refl _)) hL
  rw [ha.pull_full hc hl he,(hX M h hM).pull_full hc hn he]
  exact h.prob (hm.preimage (X.mdecorate hc)) (X.pull_full hc he)

end
end Bethe.Net
