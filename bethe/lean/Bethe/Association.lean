module
public import Bethe.Clusters
public import Mathlib.Combinatorics.SetFamily.FourFunctions

@[expose] public section
namespace Bethe.Graph
noncomputable section
open Finset Real Channel
open scoped Classical

variable {G : Graph} {A B F : Finset G.E} {e : G.E} {v u : G.V}
  {c : ℝ} {b : G.V → ℝ} {w : G.E → ℝ}

theorem weight_add (hc : 0 < c) (hb : 0 ≤ b) (hw : 0 ≤ w) (h : A ⊆ B)
    (D : Finset G.E) (hd : Disjoint D B) :
    G.weight c b w (D ∪ A) * G.weight c b w B ≤
    G.weight c b w A * G.weight c b w (D ∪ B) := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert e D he ih =>
    rw [disjoint_insert_left] at hd
    have heB : e ∉ D ∪ B := by simp [he,hd.1]
    have hsub : D ∪ A ⊆ D ∪ B := union_subset_union (Subset.refl _) h
    have heA : e ∉ D ∪ A := fun hp => heB (hsub hp)
    rw [insert_union,insert_union,weight_insert hc _ _ heA,weight_insert hc _ _ heB,
      mul_right_comm]
    rw [← mul_assoc (G.weight c b w A)]
    exact mul_le_mul (ih hd.2) (mul_le_mul_of_nonneg_left (ratio_mono hc hb e hsub) (hw _))
      (mul_nonneg (hw _) ((ratio_allowed hc hb _ _).pos hc).le)
      (mul_nonneg (weight_nn hc b hw _) (weight_nn hc b hw _))

theorem weight_lsm (hc : 0 < c) (hb : 0 ≤ b) (hw : 0 ≤ w) (A B : Finset G.E) :
    G.weight c b w A * G.weight c b w B ≤
    G.weight c b w (A ∩ B) * G.weight c b w (A ∪ B) := by
  have h := weight_add hc hb hw (inter_subset_right (s₁:=A) (s₂:=B)) (A \ B) sdiff_disjoint
  have he : A \ B ∪ (A ∩ B) = A := by ext; simp
  have he' : A \ B ∪ B = A ∪ B := by ext; simp
  rwa [he,he'] at h

def trunc (c : ℝ) (b : G.V → ℝ) (w : G.E → ℝ) (F A : Finset G.E) :=
  if A ⊆ F then G.weight c b w A else 0

theorem trunc_nn (hc : 0 < c) (b : G.V → ℝ) (hw : 0 ≤ w) (F : Finset G.E) :
    0 ≤ trunc c b w F := by
  intro A
  change 0 ≤ _
  unfold trunc
  split
  · exact weight_nn hc b hw A
  exact le_rfl

theorem trunc_lsm (hc : 0 < c) (hb : 0 ≤ b) (hw : 0 ≤ w) (F A B : Finset G.E) :
    trunc c b w F A * trunc c b w F B ≤
    trunc c b w F (A ⊓ B) * trunc c b w F (A ⊔ B) := by
  have hn := mul_nonneg (show 0 ≤ trunc c b w F (A ⊓ B) from trunc_nn hc b hw F _)
    (show 0 ≤ trunc c b w F (A ⊔ B) from trunc_nn hc b hw F _)
  by_cases ha : A ⊆ F
  · by_cases hb' : B ⊆ F
    · have hi : (A ⊓ B) ⊆ F := Subset.trans inter_subset_left ha
      have hu : A ⊔ B ⊆ F := union_subset ha hb'
      simp only [trunc,ite_eq_left ha,ite_eq_left hb',ite_eq_left hi,ite_eq_left hu]
      exact weight_lsm hc hb hw _ _
    rw [show trunc c b w F B = 0 from ite_eq_right hb',mul_zero]
    exact hn
  rw [show trunc c b w F A = 0 from ite_eq_right ha,zero_mul]
  exact hn

theorem trunc_sum (c : ℝ) (b : G.V → ℝ) (w : G.E → ℝ) (F : Finset G.E) :
    ∑ A, trunc c b w F A = G.Zsub c b w F := by
  have he : univ.filter (fun A => A ⊆ F) = F.powerset := by ext; simp
  simp only [trunc,← sum_filter,he,Zsub]

def fk (hc : 0 < c) (b : G.V → ℝ) (hw : 0 ≤ w) (F : Finset G.E) : Dist (Finset G.E) :=
  ⟨fun A => trunc c b w F A / G.Zsub c b w F,
    fun A => div_nonneg (trunc_nn hc b hw F A) (Zsub_pos hc b hw F).le, by
      rw [← Finset.sum_div,trunc_sum,div_self (Zsub_pos hc b hw F).ne']⟩

theorem fk_E (hc : 0 < c) (b : G.V → ℝ) (hw : 0 ≤ w) (F : Finset G.E) (f : Finset G.E → ℝ) :
    (fk hc b hw F).E f * G.Zsub c b w F =
    ∑ A ∈ F.powerset, G.weight c b w A * f A := by
  have he : univ.filter (fun A => A ⊆ F) = F.powerset := by ext; simp
  change (∑ A, trunc c b w F A / _ * f A) * _ = _
  simp only [div_mul_eq_mul_div,← Finset.sum_div,div_mul_cancel₀ _ (Zsub_pos hc b hw F).ne']
  simp only [trunc,ite_mul,zero_mul,← sum_filter,he]

theorem fk_lsm (hc : 0 < c) (hb : 0 ≤ b) (hw : 0 ≤ w) (F A B : Finset G.E) :
    fk hc b hw F A * fk hc b hw F B ≤ fk hc b hw F (A ⊓ B) * fk hc b hw F (A ⊔ B) := by
  let Z := G.Zsub c b w F
  change trunc c b w F A / Z * (trunc c b w F B / Z) ≤ _ / Z * (_ / Z)
  rw [div_mul_div_comm,div_mul_div_comm]
  exact div_le_div_of_nonneg_right (trunc_lsm hc hb hw F A B) (mul_self_nonneg _)

theorem associate (hc : 0 < c) (hb : 0 ≤ b) (hw : 0 ≤ w) (F : Finset G.E)
    {f g : Finset G.E → ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g) (hfm : Monotone f) (hgm : Monotone g) :
    (fk hc b hw F).E f * (fk hc b hw F).E g ≤ (fk hc b hw F).E (fun A => f A * g A) := by
  have h := fkg f g (fk hc b hw F) (fk hc b hw F).nn hf hg hfm hgm (fk_lsm hc hb hw F)
  rw [Dist.one,one_mul] at h
  exact h

theorem colors_fkg (hc : 0 < c) (hb : 0 ≤ b) (hw : 0 ≤ w) (F : Finset G.E)
    (v u : G.V) (s t : ℝ) :
    ((fk hc b hw F).E (fun A => G.color c b A v) - s) *
      ((fk hc b hw F).E (fun A => G.color c b A u) - t) ≤
    (fk hc b hw F).E (fun A => (G.color c b A v - s)*(G.color c b A u - t)) := by
  have h := associate hc hb hw F (f:=fun A => G.color c b A v) (g:=fun A => G.color c b A u)
    (fun _ => ((color_allowed hc hb _ _).pos hc).le) (fun _ => ((color_allowed hc hb _ _).pos hc).le)
    (fun _ _ hp => color_mono hc hb _ hp) (fun _ _ hp => color_mono hc hb _ hp)
  simp only [mul_sub,sub_mul,Dist.sub,Dist.left,Dist.right,Dist.const]
  linarith only [h]

end
end Bethe.Graph
