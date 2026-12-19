module
public import OddSpin.TreeEnergy

@[expose] public section
open MeasureTheory Filter Topology
open OAI.DilutedSpinGlass OAI.DilutedSpinGlass.UniversalDictionary.Flexible
open scoped NNReal
namespace OddSpin.Link
noncomputable section
open OAI.DilutedSpinGlass.UniversalDictionary.Flexible.Replacement
open HeterogeneousMarks PhysicalRoot KernelTower PrescribedTree ConcreteReservoir
attribute [local instance] carrierMeasurable carrierBorel
open Layer OddSpin.Tree Kernel
open OAI.DilutedSpinGlass.UniversalDictionary


/-! # Poisson stars agree at each value of the count

A deterministic list of controls has independent disorder signs. First
average the list, retaining its length, then vary the cost observable.
This also gives the first variation against *each* deterministic control. -/
open Counts
variable {L k : ℕ} {b : ℝ} {M : Menu L k}

lemma packet_mean (ha : Tiny (Real.tanh b)) (M : Menu L k) (f : Hier (grid L) → ℝ) :
    (packet ha (route M)).avg f =
      M.law.expect (fun a => coinMean fun e => f (single b (M.v a,e))) := by
  rw [packet_avg,route]
  simp only [plus,minus,Layer.encode,kids_node,Law.map_avg,lawOf_avg,coin_binary,
    FiniteLaw.expect_div,FiniteLaw.expect_add]
  rfl

lemma sample_star (ha : Tiny (Real.tanh b)) (M : Menu L k) (n : ℕ)
    (G : Hier (grid L) → ℕ → ℝ) :
    sampling M.law n (fun xs => signedAvg (xs.map M.v) (fun qs : List (Message Bool L k) =>
      G (sumFields b qs) qs.length)) = (copiesOf ha (route M) n).avg (fun z => G z n) := by
  induction n generalizing G with
  | zero => exact (Law.point_avg (unit (grid L)) (fun w => G w 0)).symm
  | succ n ih =>
    let P := copiesOf ha (route M) n
    let F (i : Fin M.n) (w : Hier (grid L)) (j : ℕ) :=
      coinMean (fun e => G (fuse _ w (single b (M.v i,e))) (j+1))
    have step (i : Fin M.n) :
        sampling M.law n (fun xs => signedAvg ((i::xs).map M.v) (fun qs : List (Message Bool L k) =>
          G (sumFields b qs) qs.length)) = P.avg (fun z => F i z n) := by
      simpa only [List.map_cons,signedAvg,sumFields_cons,List.length_cons,F] using ih (F i)
    rw [sampling]
    simp only [step]
    change _ = (P.bind₂ (packet ha (route M)) (fuse _)).avg _
    rw [Law.bind₂_avg]
    have he := (lawOf_avg M.law id (fun i => P.avg (fun z => F i z n))).symm
    simp only [id_eq] at he
    rw [he,Law.swap]
    simp only [lawOf_avg,id_eq,F,packet_mean ha]

lemma sample_value (ha : Tiny (Real.tanh b)) (M : Menu L k) (n : ℕ) :
    sampling M.law n (fun xs => fairStar (signedTable k b) (xs.map M.v)) =
    revenue (copiesOf ha (route M) n) + n * Real.log (Real.cosh b) := by
  have he := sample_star ha M n (fun w j => price (grid L) w + j * Real.log (Real.cosh b))
  simp only [fairStar,funext (star_cost (L:=L) (k:=k) b),he,Law.add,Law.const,revenue]

lemma sample_extra (ha : Tiny (Real.tanh b)) (M N : Menu L k) (n : ℕ) :
    sampling M.law n (fun xs => N.law.expect fun i =>
      fairStar (signedTable k b) (N.v i :: xs.map M.v)) =
    revenue (extend (copiesOf ha (route M) n) (packet ha (route N))) +
      (n+1:ℝ) * Real.log (Real.cosh b) := by
  rw [Fusion.samp_expected]
  have he (i) := sample_star ha M n (fun w j =>
    coinMean (fun e => price _ (fuse _ w (single b (N.v i,e))) +
      (j+1:ℝ)*Real.log (Real.cosh b)))
  simp only [fairStar,signedAvg,star_cost,sumFields_cons,List.length_cons,
    Nat.cast_add,Nat.cast_one,he]
  let P := copiesOf ha (route M) n
  let G (i : Fin N.n) z := coinMean (fun e => price _ (fuse _ z (single b (N.v i,e))) +
      (n+1:ℝ)*Real.log (Real.cosh b))
  change N.law.expect (fun i => P.avg (G i)) = _
  have hi := lawOf_avg N.law id (fun i => P.avg (G i))
  simp only [id_eq] at hi
  rw [←hi, Law.swap]
  simp only [lawOf_avg,id_eq,G,coinMean,FiniteLaw.expect_add,FiniteLaw.expect_const,
    Law.add,Law.const,revenue,Layer.extend,fuse_node,Law.bind₂_avg,packet_mean ha,P]


end
end OddSpin.Link
