import Selection.ConvexInterpolation
import SideLimit

/-! Convex interactions: passing to the full sequence and arbitrary side rates. -/
open Selection Real Finset Filter Topology
noncomputable section
namespace Sparse.Side
variable {Q : Type} [Fintype Q] {k : ℕ} {a b h T ε c : ℝ} {μ : Trial Q} {p : Selection.Dist Q}
  {W : Config Q k → ℝ} {X : Rate Q}

theorem convex_marked (hx : Marked X a b) (H : Window W a b) (hk : 1 ≤ k)
    (ht : 0 ≤ T) (ho : Optimum p W T X c)
    (cv : ConvexInteraction p W) (hm : Bary p μ) : value p W T X μ ≤ c := by
  by_contra! hlt
  obtain ⟨C,hc,hC⟩ := phi_cap b
  let δ := (value p W T X μ - c)/3
  have hd : 0 < δ := by unfold δ; linarith
  obtain ⟨e,he,hsmall⟩ := scale_small ((6*(k:ℝ)+2)*T) hd
  obtain ⟨m,V,g⟩ := exists_mesh Q b H.pos he
  obtain ⟨h,hh,hl⟩ := scale_small (C * (Fintype.card Q + mass (netRate V))) hd
  obtain ⟨r,hr,hu⟩ := g.no_contact H p T (mass X + T*k) hh he
  let : NeZero r := ⟨hr⟩
  obtain ⟨n,hn,hn',hnc⟩ := (hu.and ((eventually_gt_atTop 0).and
    ((positive hx H hk ht ho).eventually (gt_mem_nhds (lt_add_of_pos_right c hd))))).exists
  let : NeZero n := ⟨hn'.ne'⟩
  have h1 := convex_lower hx H g ht hh.le he hn cv hm
  have h2 := avg_le_base p n (r*n) hx.toValid H (g.marked H.pos.le H.one).toValid ht hh.le hc.le hC
  unfold penalty at h1
  unfold δ at *
  linarith

theorem unrestricted_value (hx : Valid X b) (H : Window W a b) (hk : 1 ≤ k)
    (ht : 0 ≤ T) (ho : Optimum p W T X c) (cv : ConvexInteraction p W) (hm : Bary p μ) :
    value p W T X μ ≤ c := by
  by_contra! hlt
  let δ := (value p W T X μ - c)/2
  have hd : 0 < δ := by unfold δ; linarith
  have hu := optimum_near (path hx) (continuous_const (y:=W)) (continuous_const (y:=T))
    (fun s => hx.blur (clip01_mem s)) (fun _ => H.bound) (fun _ => ht)
    (z := 0) (p := p) (c := c) (by rwa [at_zero]) hd
  have hv := value_ct p (continuous_const (y:=T)) (continuous_const (y:=W))
    (continuous_const (y:=μ)) (path hx) (fun s => hx.blur (clip01_mem s)) (fun _ => H.bound)
      (fun _ => ht)
  have h0 : c+δ < value p W T (push X (blur (clip01 0))) μ := by
    rw [at_zero]; unfold δ; linarith
  obtain ⟨s,hs,h1,h2⟩ := (near01.and ((hu.and
    (hv.continuousAt.eventually (lt_mem_nhds h0))).filter_mono nhdsWithin_le_nhds)).exists
  have hms := clip01_mem s
  have hp := (clip01_eq (show s ∈ Set.Icc (0:ℝ) 1 from ⟨hs.1.le,hs.2⟩)).symm ▸ hs.1
  have l : Marked (push X (blur (clip01 s))) (min a (clip01 s)) b :=
    ⟨hx.blur hms,le_min H.pos.le hms.1,Supports.push_map hx.supp (blur_ct _) (fun _ hw i =>
      ⟨(min_le_right _ _).trans (soft_mem hx.ge hms (hw i)).1,(soft_mem hx.ge hms (hw i)).2⟩)⟩
  have H' : Window W (min a (clip01 s)) b := ⟨lt_min H.pos hp,(min_le_left _ _).trans H.low,
    H.high,fun i => ⟨(min_le_left _ _).trans (H.mem i).1,(H.mem i).2⟩⟩
  obtain ⟨d,hD⟩ := optimum_exists l.toValid H'.bound ht p
  have hle := convex_marked l H' hk ht hD cv hm
  obtain ⟨ν,hν,rfl,_⟩ := hD
  exact (not_lt.mpr hle) ((h1 _ hν).trans h2)

/-- The unrestricted maximum exists and equals the selected value. -/
theorem unrestricted (hx : Valid X b) (H : Window W a b) (hk : 1 ≤ k)
    (ht : 0 ≤ T) (p : Selection.Dist Q) (cv : ConvexInteraction p W) :
    ∃ c, Optimum p W T X c ∧
      IsGreatest ((value p W T X) '' {μ | Bary p μ}) c ∧
      Tendsto (fun n : ℕ => free p n W T X / n) atTop (𝓝 c) := by
  obtain ⟨c,ho,hl⟩ := exposure hx H.bound hk p ht
  refine ⟨c,ho,⟨?_,?_⟩,hl⟩
  · obtain ⟨μ,hm,hc,_⟩ := ho
    exact ⟨μ,hm ▸ response_bary hx H.bound ht p μ,hc⟩
  · rintro _ ⟨μ,hm,rfl⟩
    exact unrestricted_value hx H hk ht ho cv hm
end Sparse.Side
