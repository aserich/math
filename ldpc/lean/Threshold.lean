import Processing
open OnePool Selection Real Finset Filter Topology
noncomputable section
namespace Codes.MAP
variable {X A B : Type} [Fintype A] [Fintype B]

variable {d m k : ℕ}

theorem product (U : Fin d → X → Law A) (V : Fin d → X → Law B) (D : Fin d → A → Law B)
    (hd : ∀ i, After (U i) (V i) (D i)) :
    After (rowLaw U) (rowLaw V) (rowLaw D) := by
  intro x y
  simp only [rowLaw, joint_apply]
  simp_rw [fun i => hd i (x i) (y i),← prod_mul_distrib]
  exact Fintype.prod_sum _

variable (v : Fin k → Fin d) (w : Fin k → Fin m)
def Degrades (U : Fin d → Bool → Law A) (V : Fin d → Bool → Law B) :=
  ∃ D : Fin d → A → Law B, ∀ i, After (U i) (V i) (D i)

theorem code_mono {U : Fin d → Bool → Law A} {V : Fin d → Bool → Law B}
    (h : Degrades U V) (n : ℕ) :
    entropyBits v w U n ≤ entropyBits v w V n := by
  obtain ⟨D,hd⟩ := h
  have hh := product (d:=n) (fun _ => rowLaw U) (fun _ => rowLaw V)
    (fun _ => rowLaw D) (fun _ => product U V D hd)
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Selection.Dist.mono _ (fun σ => processing _ _ _ _ hh)

variable [NeZero d] [NeZero k]
def bms (U : Fin d → Bool → Law A) :=
  ∀ i, ∃ σ : Equiv.Perm A, ∀ x y, U i (!x) y = U i x (σ y)
def b [Nonempty A] (v : Fin k → Fin d) (w : Fin k → Fin m) (U : Fin d → Bool → Law A) :=
  sSup (Set.range (scoreBits v w U))

theorem limit [Nonempty A] {U : Fin d → Bool → Law A} (h : bms U) :
    Tendsto (entropyBits v w U) atTop (𝓝 (b v w U)) := by
  obtain ⟨μ,_,_,hm,ht⟩ := (OnePool.Statement.bms v w U h).2
  have hmax : IsGreatest (Set.range (scoreBits v w U)) (scoreBits v w U μ) :=
    ⟨⟨μ,rfl⟩,by rintro _ ⟨ν,rfl⟩;exact hm ν⟩
  rwa [b,hmax.csSup_eq]

theorem limit_mono [Nonempty A] [Nonempty B] {U : Fin d → Bool → Law A}
    {V : Fin d → Bool → Law B} (hu : bms U) (hv : bms V) (hd : Degrades U V) :
    b v w U ≤ b v w V :=
  le_of_tendsto_of_tendsto' (limit v w hu) (limit v w hv) (code_mono v w hd)

theorem noise_monotone {I : Type} [Preorder I] {Y : I → Type}
    [∀ i, Fintype (Y i)] [∀ i, Nonempty (Y i)]
    (W : ∀ i, Fin d → Bool → Law (Y i)) (hs : ∀ i, bms (W i))
    (h : ∀ i j, i ≤ j → Degrades (W i) (W j)) :
    Monotone (fun i => b v w (W i)) :=
  fun i j hij => limit_mono v w (hs i) (hs j) (h i j hij)
end Codes.MAP
