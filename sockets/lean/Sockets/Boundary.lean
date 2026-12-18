module
public import Sockets.Limit

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S Q Y : Type} [Fintype S] [Fintype Q] [DecidableEq Y] [Nonempty S] [Nonempty Q]
  {k n : ℕ} {a b c t : ℝ} {M : Model S Q k} {tag : Fin k → Y}

variable {A R : Type} [Fintype A] [Fintype R] {μ : Fin k → Trial Q}
  {p : Dist S} {ν : Dist A} {ω : Dist R} {L : A → S → ℝ} {K : R → Config Q k → ℝ}

def family (p : Dist S) (v : Fin k → S → Q) (tag : Fin k → Y)
    (ν : Dist A) (L : A → S → ℝ) (ω : Dist R) (K : R → Config Q k → ℝ) :
    Model S Q k := ⟨p,draw ν L,v,draw ω K,routes tag⟩

omit [Nonempty Q] [Nonempty S] [Fintype Q] [DecidableEq Y] in
theorem finite_block (ν : Dist A) {L : A → S → ℝ} (h : ∀ a i, 0 ≤ L a i)
    (hl : ∀ i, ν.E (fun a => L a i) = 1) : ∃ b, Block (draw ν L) b := by
  let c := ∑ a, ∑ i, L a i
  have hh (a) : 0 ≤ ∑ i, L a i := sum_nonneg fun _ _ => h _ _
  exact ⟨max 1 c,Block.drawn ν (le_max_left _ _) (fun a i => ⟨h a i,
    ((single_le_sum (f := L a) (fun _ _ => h a _) (mem_univ i)).trans
      (single_le_sum (f := fun a => ∑ i, L a i) (fun _ _ => hh _) (mem_univ a))).trans
        (le_max_right _ _)⟩) hl⟩

omit [Nonempty S] [Nonempty Q] in
theorem family_ready (p : Dist S) (v : Fin k → S → Q) (tag : Fin k → Y)
    (hL : ∀ a i, 0 ≤ L a i) (hl : ∀ i, ν.E (fun a => L a i) = 1)
    (hK : ∀ r z, 0 ≤ K r z) (hk : ∀ z, ω.E (fun r => K r z) = 1) :
    ∃ b, Ready (family p v tag ν L ω K) tag b := by
  obtain ⟨a,ha⟩ := finite_block ν hL hl
  obtain ⟨b,hb⟩ := finite_block ω hK hk
  exact ⟨max (max a b) (Fintype.card S:ℝ),
    ha.wider ((le_max_left _ _).trans (le_max_left _ _)),
    hb.wider ((le_max_right _ _).trans (le_max_left _ _)),le_max_right _ _,rfl⟩

def inbox (M : Model S Q k) (μ : Fin k → Trial Q) :=
  deliver M.routing M.port (message M.factor μ)

def balance (M : Model S Q k) (μ : Fin k → Trial Q) :=
  ∀ i f, Continuous f → av (μ i) f = (M.routing i).E fun j =>
    (M.localObs ⋆ₛ stack (omitAt (inbox M μ) j)) fun v =>
      weighted M.prior (fun q => f (q.image (M.port j))) ((M.prior : S → ℝ)*v)

def potential (M : Model S Q k) (μ : Fin k → Trial Q) :=
  single M.prior M.localObs (inbox M μ) - ((k:ℝ)-1) * H M.factor μ

omit [Nonempty Q] [Nonempty S] [DecidableEq Y] in
@[simp] theorem sent_one (M : Model S Q k) (μ : Fin k → Trial Q) :
    sent M (stage Q k 1) μ = message M.factor μ := by
  funext i
  simp [sent,stage]

omit [Nonempty Q] [Nonempty S] [DecidableEq Y] in
theorem Sound.balance_iff (l : Sound M b) :
    balance M μ ↔ B M (stage Q k 1) μ = μ := by
  have hu := deliver_chan M.routing M.port l.ge (message_chan l.fac μ)
  have he (i) (f : Dist Q → ℝ) (hf : Continuous f) :
      av (B M (stage Q k 1) μ i) f = (M.routing i).E fun j =>
        (M.localObs ⋆ₛ stack (omitAt (inbox M μ) j)) fun v =>
          weighted M.prior (fun q => f (q.image (M.port j))) ((M.prior : S → ℝ)*v) := by
    rw [B,sent_one,cavity,transposeLaws,lawSum_av _ _ _ hf]
    refine (M.routing i).eq fun j => ?_
    rw [report,project_av _ _ _ hf,hole]
    exact (l.loc.both (stack_chan l.ge (omit_chan l.ge hu j))).out_test _
      (hf.comp (Selection.Dist.image_ct _))
  constructor
  · intro h
    exact funext fun i => av_ext fun f hf => (he i f hf).trans (h i f hf).symm
  intro h i f hf
  rw [← he i f hf,h]

omit [Nonempty Q] [Nonempty S] [DecidableEq Y] in
theorem potential_eq (M : Model S Q k) (μ : Fin k → Trial Q) :
    J M (stage Q k 1) μ = potential M μ := by
  rw [J,sent_one]
  change F M (message M.factor μ) - ((k:ℝ)-1)*1*H M.factor μ = _
  rw [mul_one];rfl

theorem finite_limit (p : Dist S) (v : Fin k → S → Q) (tag : Fin k → Y)
    (hL : ∀ a i, 0 ≤ L a i) (hl : ∀ i, ν.E (fun a => L a i) = 1)
    (hK : ∀ r z, 0 ≤ K r z) (hk : ∀ z, ω.E (fun r => K r z) = 1) :
    let M := family p v tag ν L ω K
    ∃ μ, balance M μ ∧ (∀ τ, balance M τ → potential M τ ≤ potential M μ) ∧
      Tendsto (density M tag) atTop (𝓝 (potential M μ)) := by
  obtain ⟨b,l⟩ := family_ready p v tag hL hl hK hk
  dsimp only
  simp only [l.sound.balance_iff,← potential_eq]
  exact l.attained

end
end Sockets

