module
public import OnePool.Pointwise
public import OnePool.Site

@[expose] public section
open Real Selection Sockets OnePool MeasureTheory Finset Filter Topology
noncomputable section
namespace Codes.Density

/- Counting an arbitrary subfamily of coordinates, including the empty support. -/
variable {k m d : ℕ}

def tails (I : Finset (Fin (k+1))) := univ.filter fun i : Fin k => i.succ ∈ I
theorem tails_card (I : Finset (Fin (k+1))) :
    I.card = (if 0 ∈ I then 1 else 0) + (tails I).card := by
  have he (J : Finset (Fin k)) :
      J.card = ∑ i : Fin k, if i ∈ J then 1 else 0 := by
    rw [← sum_filter]
    simp
  have hj : I.card = ∑ i : Fin (k+1), if i ∈ I then 1 else 0 := by
    rw [← sum_filter]; simp
  rw [hj,Fin.sum_univ_succ,he]
  simp [tails]

theorem prediction_split (I : Finset (Fin (k+1))) (x : Bias) (p : Fin k → Bias) :
    prediction I (Fin.cons x p) =
      (if 0 ∈ I then mag x else 1) * prediction (tails I) p := by
  have he (J : Finset (Fin (k+1))) (u : Fin (k+1) → Bias) :
      prediction J u = ∏ i : Fin (k+1), if i ∈ J then mag (u i) else 1 := by
    rw [← prod_filter]
    simp [prediction]
  rw [he,Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]
  rw [← prod_filter]
  rfl

def expand (μ : Belief) (g : ℝ → ℝ) (n : ℕ) :=
  batch (av μ) n fun z => g (prediction univ z)

theorem expand_next (μ : Belief) (g : ℝ → ℝ) (n : ℕ) :
    expand μ g (n+1) = av μ (fun x => expand μ (fun y => g (mag x*y)) n) := by
  simp [expand,batch,prediction,Fin.prod_univ_succ]

theorem unused (μ : Belief) (I : Finset (Fin k)) (g : ℝ → ℝ) :
    (batch (av μ) k fun p => g (prediction I p)) = expand μ g I.card := by
  induction k generalizing g with
  | zero => have hi : I = ∅ := by ext i; exact Fin.elim0 i
            rw [hi,card_empty]; simp [batch,expand,prediction]
  | succ k ih =>
    rw [batch, tails_card I]
    by_cases h : 0 ∈ I
    · simp only [h,↓reduceIte, prediction_split]
      rw [add_comm,expand_next]
      exact congrArg (av μ) (funext fun x => ih (tails I) (fun y => g (mag x*y)))
    · simp only [prediction_split,h,↓reduceIte,one_mul,zero_add,av_const]
      exact ih _ _

theorem single_check {I : Finset (Fin k)} {j : Fin k} (hj : j ∈ I) (μ : Belief) :
    message (hard I) (common _ μ) j = send (I.card-1) μ := by
  funext f
  rw [send,message_soft hj,message_soft (mem_univ _)]
  simp only [common,inputs,tensor_same]
  rw [unused μ _ (fun z => OnePool.soft z f),unused μ _ (fun z => OnePool.soft z f)]
  simp [card_erase_of_mem,hj]

theorem use_copies (I : Finset (Fin k)) (L : Rate Bool) :
    stack (fun i => if i ∈ I then L else skipObs) = copies L I.card := by
  induction k with
  | zero => have hi : I = ∅ := by ext i; exact Fin.elim0 i
            rw [hi,card_empty]; simp
  | succ k ih =>
    have he : Fin.tail (fun i => if i ∈ I then L else skipObs) =
        (fun i => if i ∈ tails I then L else skipObs) := by
      funext i; simp [Fin.tail,tails]
    rw [stack_next,he,ih,tails_card I]
    by_cases h : 0 ∈ I
    · simp [h,add_comm 1,copies_next]
    · simp [h]


def typed (v : Fin k → Fin d) (w : Fin k → Fin m) (L : Fin d → Rate Bool) :
    Profile Bool Unit d m k :=
  ⟨fun _ => fair,L,v,w,fun r => hard (atCheck w r),fun _ => ()⟩

variable [NeZero k] [NeZero d] (v : Fin k → Fin d) (w : Fin k → Fin m) (L : Fin d → Rate Bool)

omit [NeZero k] in
theorem deg_sum : (Selection.Dist.uniform (Fin d)).E
    (fun a => ((atCheck v a).card:ℝ)) = (k:ℝ)/d := by
  rw [Selection.Dist.uniform_E]
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] using
    congrArg (· / (d:ℝ)) (by_degree v (fun _ => 1)).symm

def scheme : Scheme (Fin d) (Fin m) where
  α := Selection.Dist.uniform _
  ρ := (Selection.Dist.uniform (Fin k)).image w
  v a := (atCheck v a).card
  j r := (atCheck w r).card - 1
  pos := by rw [deg_sum]; have hk := NeZero.pos k; have hd := NeZero.pos d; positivity

theorem scheme_mean : (scheme v w).mean = (k:ℝ)/d := deg_sum v

theorem scheme_edge (f : Fin d → ℝ) :
    (scheme v w).edge.E f = (Selection.Dist.uniform (Fin k)).E (fun i => f (v i)) := by
  apply mul_left_cancel₀ (scheme v w).mean_pos.ne'
  rw [Scheme.size_biased,scheme_mean,Selection.Dist.uniform_E,by_degree]
  change (Selection.Dist.uniform (Fin d)).E _ = _
  rw [Selection.Dist.uniform_E,Fintype.card_fin,Fintype.card_fin]
  change (∑ a, ((atCheck v a).card:ℝ) * f a) / d = _
  have hk := NeZero.pos k
  have hd := NeZero.pos d
  field_simp

theorem receive (x : Belief) (i : Fin k) :
    (typed v w L).received 1 (common k x) i = (scheme v w).feed x := by
  funext f
  rw [Profile.received,route,uniform_route,Scheme.feed]
  change _ = ((Selection.Dist.uniform (Fin k)).image w).E (fun r => send ((atCheck w r).card-1) x f)
  rw [Selection.Dist.image_E]
  apply Selection.Dist.eq
  intro j
  simp [Profile.factors,typed,single_check (check_mem.mpr rfl : j ∈ atCheck w (w j))]

theorem root_eq (x : Belief) (a : Fin d) :
    (typed v w L).root 1 (common k x) a = (scheme v w).root L x a := by
  rw [Profile.root,funext (receive v w L x),Sockets.sites,Scheme.root]
  apply congrArg (L a ⋆ₛ ·)
  rw [show (scheme v w).v a = (atCheck v a).card from rfl,← use_copies (atCheck v a)]
  refine congrArg stack (funext fun j => ?_)
  simp [keepFor,typed,check_mem,eq_comm]
  rfl

theorem omit_eq (x : Belief) (i : Fin k) :
    (typed v w L).without 1 (common k x) i =
      out fair ((scheme v w).openSite L x (v i)) := by
  simp only [Profile.without,hole,funext (receive v w L x),Scheme.openSite]
  apply congrArg (out fair)
  apply congrArg (L (v i) ⋆ₛ ·)
  have he : (scheme v w).v (v i)-1 = ((atCheck v (v i)).erase i).card :=
    (card_erase_of_mem (check_mem.mpr rfl)).symm
  rw [he,← use_copies]
  refine congrArg stack (funext fun j => ?_)
  by_cases h : j = i
  · simp [omitAt,h]
  · simp [omitAt,h,keepFor,typed,check_mem,eq_comm]

theorem update_eq (x : Belief) (i : Fin k) :
    (typed v w L).step 1 (common k x) i = (scheme v w).B L x := by
  rw [Profile.step,uniform_route,funext (omit_eq v w L x)]
  apply av_ext
  intro f hf
  rw [Scheme.B,lawSum_av _ _ _ hf,lawSum_av _ _ _ hf,scheme_edge]


theorem adjust_degree (x : Belief) :
    (scheme v w).adjust x = (∑ r, OnePool.correction x (atCheck w r).card) / d := by
  rw [Scheme.adjust,scheme_mean]
  let f (r) := OnePool.correction x ((atCheck w r).card-1+1) /
    (((atCheck w r).card-1:ℕ) + 1:ℝ)
  change _ * ((Selection.Dist.uniform (Fin k)).image w).E f = _
  rw [Selection.Dist.image_E,Selection.Dist.uniform_E,Fintype.card_fin,by_degree]
  have e (r) : (atCheck w r).card * f r = OnePool.correction x (atCheck w r).card := by
    unfold f
    cases (atCheck w r).card with
    | zero => simp [OnePool.correction]
    | succ j =>
      simp only [Nat.add_sub_cancel,Nat.cast_succ]
      exact mul_div_cancel₀ _ (by positivity)
  have hk := NeZero.pos k
  have hd := NeZero.pos d
  simp_rw [e]
  field_simp

theorem functional_eq (x : Belief) :
    functional (typed v w L) x = (scheme v w).bethe L x := by
  rw [Scheme.bethe,adjust_degree,Scheme.sites,functional,add_div]
  simp_rw [root_eq v w L]
  rw [show (scheme v w).α = Selection.Dist.uniform (Fin d) from rfl,
    Selection.Dist.uniform_E,Fintype.card_fin]
  rfl

theorem fixed_iff (x : Belief) :
    (typed v w L).step 1 (common k x) = common k x ↔ (scheme v w).B L x = x := by
  rw [funext (update_eq v w L x)]
  exact ⟨fun h => congrFun h 0,fun h => funext fun _ => h⟩

end Codes.Density
