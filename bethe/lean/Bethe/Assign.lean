module
public import Bethe.RawObservation

@[expose] public section
namespace Bethe.Net
noncomputable section
open Finset Real Filter Topology MeasureTheory
open scoped Classical

open scoped ENNReal

variable {c W : ℝ} {a b : Net c W} {i j k p : ℕ}


/-- A deterministic decoration is invariant under agreement of all
unordered observations of the underlying tree, ignoring x and u. -/
structure Assign (c W : ℝ) where
  val : Net c W → ℕ → ℝ
  ok : ∀ a i, Allowed c (val a i)
  meas : ∀ i, Measurable fun a => val a i
  agree : ∀ {a b : Net c W} {i j}, (∀ P r, a.code P r i = b.code P r j) →
    val a i = val b j

namespace Assign
variable (X : Assign c W)

def put (a : Net c W) : Net c W :=
  {a with
    x := X.val a
    u := fun i j => logOdds c (send c (a.w i j) (X.val a i) (X.val a j))
    hx := X.ok a}

def decorate (r : Root c W) : Root c W := (X.put r.1,r.2)

theorem mput (hc : 0 < c) : Measurable X.put := by
  apply Net.measurable
  refine marr.fst.prodMk (marr.snd.fst.prodMk (marr.snd.snd.fst.prodMk
    ((Measurable.of_eval X.meas).prodMk (Measurable.of_eval (fun i =>
    Measurable.of_eval fun j => ?_)))))
  have h := meas_send hc (mw i j) (X.meas i) (X.meas j) (fun a => (a.hw _ _).1)
    (fun a => (X.ok a i).unit hc) (fun a => (X.ok a j).unit hc)
  exact ((measurable_const.mul h).div (measurable_const.sub h)).log

theorem mdecorate (hc : 0 < c) : Measurable X.decorate :=
  ((X.mput hc).comp measurable_fst).prodMk measurable_snd

theorem iso_val (E : Iso a b) (hi : i ∈ E.dom) : X.val a i = X.val b (E.e i) :=
  X.agree (fun P r => E.code_eq P r hi)

def iso (E : Iso a b) : Iso (X.put a) (X.put b) where
  dom := E.dom
  e := E.e
  inj := E.inj
  closed := E.closed
  adj := E.adj
  field := E.field
  weight := E.weight
  aux _ hi := X.iso_val E hi
  msg i hi j hj := by
    change logOdds c (send c (a.w i j) (X.val a i) (X.val a j)) =
      logOdds c (send c (b.w (E.e i) (E.e j)) (X.val b (E.e i)) (X.val b (E.e j)))
    rw [E.weight i hi j hj,X.iso_val E hi,X.iso_val E (E.closed _ hi _ hj)]

def applyLaw (hc : 0 < c) (L : Law c W) : Law c W where
  μ := L.μ.map X.decorate
  prob := ⟨by
    rw [Measure.map_apply (X.mdecorate hc) MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  transport f hf hi hz := by
    have hm : Measurable (fun s : Root c W => ∑' j, f s.1 s.2 j) :=
      Measurable.tsum fun j => meas_select (f:=fun (r : Root c W) i => f r.1 i j)
        (fun i => (hf i j).comp measurable_fst) measurable_snd
    have hn : Measurable (fun s : Root c W => ∑' j, f s.1 j s.2) :=
      Measurable.tsum fun j => meas_select (f:=fun (r : Root c W) i => f r.1 j i)
        (fun i => (hf j i).comp measurable_fst) measurable_snd
    rw [lintegral_map hm (X.mdecorate hc),lintegral_map hn (X.mdecorate hc)]
    exact L.transport (fun a => f (X.put a)) (fun i j => (hf i j).comp (X.mput hc))
      (fun E i e j e' => hi (X.iso E) i e j e') (fun a i j => hz (X.put a) i j)

theorem same (hc : 0 < c) (L : Law c W) : L.Same (X.applyLaw hc L) := by
  intro P r f _
  have hm : Measurable fun s : Root c W => f (s.1.code P r s.2) := by
    have he : (fun s : Root c W => f (s.1.code P r s.2)) =
        fun s => f (L.tree.code P r (draw (s,0))) := by
      funext s
      exact congrArg f (L.code_eq P r s.1 0 s.2)
    rw [he]
    exact (meas_discrete f (L.tree.mcode P r)).comp (mdraw.comp
      (measurable_id.prodMk measurable_const))
  change _ = ∫ s, f (s.1.code P r s.2) ∂L.μ.map X.decorate
  rw [integral_map (X.mdecorate hc).aemeasurable hm.aestronglyMeasurable]
  exact integral_congr_ae (Eventually.of_forall fun s =>
    congrArg f (same_code (a:=s.1) (b:=X.put s.1) rfl rfl rfl P r s.2))

end Assign
end
end Bethe.Net
