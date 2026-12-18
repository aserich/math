module
public import Selection.BinaryStationarity
public import Dilute.Sharp

/-! The sign-invariant relaxation and the disassortative optimum. -/
@[expose] public section
open Real Finset Filter Topology Selection Selection.Optimizers
noncomputable section
namespace Sparse.Binary
variable {μ ν ρ τ : Trial Bool} {c δ b t a d : ℝ} {p : Law}

theorem symmetric_kernel (δ : ℝ) : link 1 δ = Dilute.W δ := by
  ext i
  cases h : i 0 <;> cases h' : i 1 <;> norm_num [link,spin,Dilute.W,h,h'] <;> ring

theorem flip_prior : Dilute.prior.image flip = Dilute.prior := by
  apply Selection.Dist.ext
  intro i
  rw [image_value,Dilute.fair,Dilute.fair]

theorem flip_mark (c δ : ℝ) (x : Law) :
    mark c δ (mean x) ∘ flip = mark c δ (mean (x.image flip)) := by
  rw [flip_mean]
  funext i
  cases i <;> simp [flip,mark,spin]

theorem invariant_messages (t c δ : ℝ) (hs : reflect μ = μ) :
    Same (pull (messages t (link c δ) μ) flip) (messages t (link c δ) μ) := by
  have he (f) : messages t (link c δ) μ f =
      (2*t) * av μ (fun x => f (mark c δ (mean x))) := by
    simp [messages,Fin.sum_univ_two,batch,first,second,Fin.cons_zero]
    ring
  refine ⟨fun f hf => ?_⟩
  have ht : Continuous (mark c δ) := continuous_pi fun i =>
    continuous_const.add (continuous_const.mul continuous_id)
  have heq := reflect_eval μ (f:=fun x => f (mark c δ (mean x))) (hf.comp (ht.comp mean_ct))
  rw [hs] at heq
  rw [pull_apply,he,he]
  simp only [flip_mark,heq]

theorem symmetric_response (hw : ∀ i, link c δ i ∈ Set.Icc 0 b) (hb : 1 ≤ b) (ht : 0 ≤ t)
    (hs : reflect μ = μ) :
    reflect (response Dilute.prior (link c δ) t 0 μ) =
    response Dilute.prior (link c δ) t 0 μ := by
  have r := messages_valid hb hw ht μ
  have h := flip_prior
  apply av_ext
  intro f hf
  rw [response,zero_add,reflect_eval _ hf]
  have hc : Continuous fun x : Law => f (x.image flip) := hf.comp (Selection.Dist.image_ct flip)
  have he := ref_update r Dilute.prior flip hc
  rw [(invariant_messages _ _ _ hs).update_eq (r.pull flip) r _] at he
  rw [he]
  refine Eq.trans ?_ (ref_update r Dilute.prior id hf).symm
  exact r.observe_eq (test_growth Dilute.prior flip hc) (test_growth Dilute.prior id hf)
    zero_le_one fun _ hv => image_test h hv f

theorem symmetric_fixed (hδ : |δ| < 1) (hd : δ ≠ 0) (ht : 0 < t)
    (hm : Bary Dilute.prior μ) (hs : reflect μ = μ)
    (hmax : ∀ ξ, Bary Dilute.prior ξ → reflect ξ = ξ →
      bethe Dilute.prior (Dilute.W δ) t ξ ≤ bethe Dilute.prior (Dilute.W δ) t μ) :
    Fixed Dilute.prior (Dilute.W δ) t μ := by
  have hw := Dilute.bounded hδ.le
  apply (Selection.fixed_iff hw (by norm_num) ht.le).mpr
  rw [← symmetric_kernel] at hw ⊢
  refine maximal_symmetric_fixed (Valid.zero (by norm_num)) hw ht hδ hd hm hs
    (symmetric_response hw (by norm_num) ht.le hs) ?_
  simpa only [symmetric_kernel,value_zero] using hmax

theorem disassortative_fixed (hδ : |δ| < c) (hd : δ < 0) (ht : 0 < t)
    {L : Rate Bool} (hl : Valid L b) (hw : ∀ i, link c δ i ∈ Set.Icc 0 b)
    (hm : Bary p μ) (hmax : ∀ ξ, Bary p ξ → value p (link c δ) t L ξ ≤
      value p (link c δ) t L μ) : response p (link c δ) t L μ = μ := by
  refine strict_second_fixed hl hw ht hm hmax fun ξ hb hne => ?_
  rw [second_eq]
  exact mul_pos two_pos (quadratic_strict hδ hd hm hb hne)

theorem disassortative_convex (p : Law) (hδ : |δ| < c) (hd : δ < 0) :
    ConvexInteraction p (link c δ) := by
  have hk (μ : Trial Bool) : energy (link c δ) μ = kernel c δ μ μ := by
    have hh := cross_self (link c δ) μ
    rw [cross_kernel] at hh
    norm_num at hh
    linarith
  intro μ ν hm hn s hs
  have hq : 0 ≤ quadratic c δ μ ν := by
    by_cases h : ν = μ
    · simp [quadratic,h]
    exact (quadratic_strict hδ hd hm hn h).le
  have hh := mul_nonneg (mul_nonneg hs.1 (sub_nonneg.mpr hs.2)) hq
  rw [hk,hk,hk,kernel_chord,kernel_symm c δ μ,kernel_symm c δ ν,kernel_chord,
    kernel_chord,clip01_eq hs]
  unfold quadratic at hh
  linarith

theorem window (hδ : |δ| < 1) :
    Window (Dilute.W δ) ((1-|δ|)/2) 2 := by
  refine ⟨by linarith, by linarith [abs_nonneg δ], le_rfl,fun z =>
    ⟨?_,(Dilute.bounded hδ.le z).2⟩⟩
  unfold Dilute.W
  split <;> linarith [le_abs_self δ,neg_le_abs δ]

theorem exchange (δ : ℝ) : Exchangeable (Dilute.W δ) := by
  intro e z
  simp [Dilute.W]

def symmetricSlice : Set (Trial Bool) := {μ | Bary Dilute.prior μ ∧ reflect μ = μ}

theorem symmetric_maximum (hδ : |δ| < 1) (hd : δ ≠ 0) (ht : 0 < t)
    (ho : Optimum Dilute.prior (Dilute.W δ) t 0 d) :
    IsGreatest ((bethe Dilute.prior (Dilute.W δ) t) '' symmetricSlice) d := by
  have H := window hδ
  have ha : (1-|δ|)/2 < 1 := by linarith [abs_nonneg δ]
  obtain ⟨β,hβ,_⟩ := distinguished H ha (by decide) ht.le ho
  have hβs := Optimizers.invariant H ha (by decide) ht.le (exchange _) ho hβ flip
  refine ⟨⟨β,⟨best_bary H.bound H.one ht.le hβ.1,hβs⟩,by simpa using hβ.1.2⟩,?_⟩
  have hc : Continuous reflect := by
    refine law_ct fun f hf => ?_
    simp only [reflect_eval _ hf]
    exact av_ct (hf.comp (Selection.Dist.image_ct flip))
  have hs : IsCompact symmetricSlice :=
    (compact_bary Dilute.prior).inter_right (isClosed_eq hc continuous_id)
  have hv : Continuous (bethe Dilute.prior (Dilute.W δ) t) := by
    have hl := Valid.zero (S:=Bool) H.one
    have hi : Varies fun _ : Trial Bool => (0 : Rate Bool) := hl.fixed
    simpa only [id_eq,value_zero] using value_ct Dilute.prior (continuous_const (y:=t))
      (continuous_const (y:=Dilute.W δ)) continuous_id @hi (fun _ => hl)
      (fun _ => H.bound) (fun _ => ht.le)
  obtain ⟨μ,hm,hmax⟩ := hs.exists_isMaxOn
    ⟨β,best_bary H.bound H.one ht.le hβ.1,hβs⟩ hv.continuousOn
  have hf := symmetric_fixed hδ hd ht hm.1 hm.2 (fun _ hh he => hmax ⟨hh,he⟩)
  obtain ⟨_,_,_,hd'⟩ := ho
  rintro _ ⟨ξ,hx,rfl⟩
  exact (hmax hx).trans (by simpa using hd' μ ((Selection.fixed_iff H.bound H.one ht.le).mp hf))
