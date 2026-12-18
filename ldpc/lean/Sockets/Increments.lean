module
public import Sockets.Install

@[expose] public section
namespace Sockets
open Selection Real Finset MeasureTheory Filter Topology
noncomputable section

variable {S Q Y : Type} {n k m d N j l : ℕ} {a b C c t δ ε : ℝ}
  {tag : Fin k → Y} {i u : Fin k} {r z : Fin n} {D E : Fin k → Rate Q}
variable [Fintype S] {M : Model S Q k} {A A' : Sheet Q k n} {e σ τ : Design n tag}
  {K L : Rate (Config S n)} {p : Dist S} {q : Dist (Config S n)}

variable {V : Fin d → Rate (Config Q k)} {h : ℝ} {g : Fin d → Fin n}

theorem install_live (M : Model S Q k) (hr : r ∈ free A) :
    Install M A (Function.update A r .live) (fun _ : Fin 1 => r) (fun _ => M.factor) where
  inj := Function.injective_of_subsingleton _
  fresh _ := hr
  here _ := by rw [Function.update_self];rfl
  there _ h := Function.update_of_ne (h 0) _ _

theorem install_pair (M : Model S Q k) (hr : r ∈ free A) (hz : z ∈ free A) (he : r ≠ z)
    (D : Fin k → Rate Q) :
    Install M A (Function.update (Function.update A r .live) z (.tests D))
      ![r,z] ![M.factor,testRow D] where
  inj := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [he,he.symm]
  fresh i := by
    fin_cases i
    · exact hr
    exact hz
  here i := by
    fin_cases i
    · change rowChannel M.factor (Function.update (Function.update A r .live) z (.tests D) r) = M.factor
      rw [Function.update_of_ne he,Function.update_self]
      rfl
    change rowChannel M.factor (Function.update (Function.update A r .live) z (.tests D) z) = testRow D
    rw [Function.update_self]
    rfl
  there x h := by rw [Function.update_of_ne (show x ≠ z from h 1),
    Function.update_of_ne (show x ≠ r from h 0)]

variable [DecidableEq Y] [Nonempty S] [Fintype Q]

def Accurate (M : Model S Q k) (tag : Fin k → Y) (n' : ℕ) [NeZero n']
    (N d : ℕ) (b δ ε : ℝ) :=
  ∀ (A A' : Sheet Q k n'), Legal A b → Legal A' b → δ*n' ≤ (free A).card →
    ∀ (hA : (free A).Nonempty) (g : Fin d → Fin n') (V : Fin d → Rate (Config Q k)),
      Install M A A' g V → (∀ i, Block (V i) (roof k b)) →
      |pinTotal M tag A' N - pinTotal M tag A N -
        ∑ i, rowBenchmark M tag hA N (H (V i))| ≤ ε

theorem Ready.inserts (hδ : 0 < δ) (hh : 0 < h) (he : 0 < ε) (l : Ready M tag b) (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (N : ℕ) [NeZero N], h*n ≤ (N:ℝ) →
      Accurate M tag n N d b δ ε := by
  filter_upwards [l.panel_gains hδ hh he (one_le_pow₀ l.top (n := d)) (Wire d k)]
    with n hn _ N _ hN A A' v v' hz hA g V I hv
  rw [I.fee l v v' hA l.top hv,← sampled_rows M tag hA N l.top hv]
  exact hn N hN A v hz hA (sources g) (sources_inj I.inj) (fun i => I.fresh i.1) _
    (coupled_block l.top hv)

variable [NeZero n] {hA : (free A).Nonempty}

theorem Accurate.live (ha : Accurate M tag n N 1 b δ ε)
    (l : Ready M tag b) (v : Legal A b) (hz : δ*n ≤ (free A).card)
    (hA : (free A).Nonempty) (hr : r ∈ free A) :
    |pinTotal M tag (Function.update A r .live) N - pinTotal M tag A N -
      rowBenchmark M tag hA N (H M.factor)| ≤ ε := by
  simpa only [Fin.sum_univ_one] using ha A _ v (v.replace r (Row.legal_live l.ge)) hz hA _ _
    (install_live M hr) (fun _ => l.fac.wider (roof_ge _ l.ge))

theorem Accurate.pair [NeZero N] (ha : Accurate M tag n N 2 b δ ε)
    (l : Ready M tag b) (v : Legal A b) (hs : δ*n ≤ (free A).card)
    (hA : (free A).Nonempty) (hr : r ∈ free A) (hz : z ∈ free A) (he : r ≠ z)
    (hd : ∀ i, Block (D i) b) (p : Dist Q) :
    |pinTotal M tag (Function.update (Function.update A r .live) z (.tests D)) N -
      pinTotal M tag A N - (rowBenchmark M tag hA N (H M.factor) +
        price (gridVec p N (meanLaw M tag hA)) D)| ≤ ε := by
  have ht (i : Fin 2) : Block (![M.factor,testRow D] i) (roof k b) := by
    fin_cases i
    · exact l.fac.wider (roof_ge _ l.ge)
    exact row_block (R := .tests D) hd l.fac
  have hh := ha A _ v ((v.replace r (Row.legal_live l.ge)).replace z
    (R := .tests D) hd) hs hA _ _ (install_pair M hr hz he D) ht
  rw [Fin.sum_univ_two] at hh
  rw [← quote_tests M tag hA p l.ge (fun i => (hd i).toChan)]
  exact hh

end
end Sockets

