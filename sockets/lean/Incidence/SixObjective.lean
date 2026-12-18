module
public import Incidence.SixRoutes

@[expose] public section
open Selection Finset Filter Topology Real Sockets OnePool
open Codes.MET
noncomputable section
namespace Codes.Density.Xor
open Stability
variable {k : ℕ}


theorem de (lift : Bool) (a b : Ends) :
    DE node check (tags lift) emptyL (glue a b) = glue (step lift b) (step lift a) := by
  let D := received check (tags lift) (glue a b)
  have hl : D ∘ l = feed lift b := funext fun i => (messages lift a b i).1
  have hr : D ∘ r = feed lift a := funext fun i => (messages lift a b i).2
  funext u
  revert u
  apply for_ports
  · intro i
    rw [gl]
    apply av_ext;intro f hf
    rw [DE,step,lawSum_av _ _ _ hf,lawSum_av _ _ _ hf,draw _ _ (Or.inl rfl)]
    apply Selection.Dist.eq; intro j
    rw [(holes D j).1,hl];rfl
  intro i
  rw [gr]
  apply av_ext;intro f hf
  rw [DE,step,lawSum_av _ _ _ hf,lawSum_av _ _ _ hf,draw _ _ (Or.inr rfl)]
  apply Selection.Dist.eq; intro j
  rw [(holes D j).2,hr];rfl

theorem fixed (lift : Bool) (a b : Ends) :
    DE node check (tags lift) emptyL (glue a b) = glue a b ↔ closed lift a b := by
  rw [de]
  constructor
  · intro h
    exact ⟨funext fun i => by simpa using congrFun h.symm (l i),
      funext fun i => by simpa using congrFun h.symm (r i)⟩
  exact fun h => congrArg₂ glue h.1.symm h.2.symm

theorem pair_loss (i j : Fin k) (h : i ≠ j) (x : State k) :
    checkLoss {i,j} x = pairCost (x i) (x j) / log 2 := by
  have hi (I : Finset (Fin k)) := info_series I x (by simp : |(1 : ℝ)| ≤ 1)
  have hs : log 2 - info {j} 1 x - info {i} 1 x + info {i,j} 1 x = pairCost (x i) (x j) := by
    refine ((((ones.sub (hi {j})).sub (hi {i})).add (hi {i,j}))).unique
      ((pair_series _ _).congr_fun fun t => ?_)
    simp [mon,h];ring
  have he : ({i,j} : Finset _).erase j = {i} := by rw [Finset.pair_comm,erase_insert (by simpa using h.symm)]
  simp [checkLoss,he,h,checkBits_eq,← hs]
  ring

theorem identity (lift : Bool) (a b : Ends) :
    MET.potential node check (tags lift) emptyL (glue a b) = bethe lift a b := by
  let D := received check (tags lift) (glue a b)
  have hl : D ∘ l = feed lift b := funext fun i => (messages lift a b i).1
  have hr : D ∘ r = feed lift a := funext fun i => (messages lift a b i).2
  have he (i) : checkLoss (atCheck check i) (glue a b) =
      pairCost (a i) (b i) / log 2 := by
    rw [port_set,pair_loss _ _ (apart i),gl,gr]
  rw [MET.potential,Fin.sum_univ_two]
  simp only [he,← sum_div,g,emptyL,skip_together]
  rw [(sites D).1,(sites D).2,hl,hr]
  unfold bethe site
  push_cast;ring
end Codes.Density.Xor
