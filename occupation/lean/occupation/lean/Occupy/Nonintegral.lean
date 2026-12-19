module
public import Occupy.Homogeneous
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Data.Nat.Choose.Dvd

@[expose] public section
namespace Occupy
open Real Finset Filter Topology
noncomputable section
variable {r s k a b n m d j i : ℕ} {u x y z c t : ℝ}

theorem central_not_power (hr : 2 ≤ r) (hd : 0 < d) :
    (r+r).choose r ^d ≠ (2^2)^m := by
  obtain ⟨p,hp,pr,up⟩ := Nat.exists_prime_lt_and_le_two_mul r (by omega)
  intro h
  have dv := hp.dvd_choose_add pr pr (by omega)
  have he := dv.trans (dvd_pow_self _ hd.ne')
  rw [h] at he
  have hp2 := Nat.le_of_dvd (by decide : 0 < 2)
    (hp.dvd_of_dvd_pow (hp.dvd_of_dvd_pow he))
  omega

/-- No integral variable degree is exactly critical. -/
theorem critical_ne (hr : 0 < r) (hs : 0 < s) (hk : 3 ≤ r+s) (d : ℕ) :
    critical r s ≠ d := by
  intro h
  obtain ⟨hl,hu⟩ := critical_bounds hr hs hk
  have hd : 2 < d := by rw [h] at hl; exact_mod_cast hl
  let g := r.gcd s
  let a := r/g
  let b := s/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left s hr
  have ha : 0 < a := Nat.div_pos (Nat.le_of_dvd hr (Nat.gcd_dvd_left _ _)) hg
  have hb : 0 < b := Nat.div_pos (Nat.le_of_dvd hs (Nat.gcd_dvd_right _ _)) hg
  have ra : g*a = r := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have sb : g*b = s := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have cop : a.Coprime b := Nat.coprime_div_gcd_div_gcd hg
  have ht : total r s = g * total a b := by
    have e := total_scale (show (0:ℝ) ≤ g by positivity) (show (0:ℝ) ≤ a by positivity)
      (show (0:ℝ) ≤ b by positivity)
    rw [← Nat.cast_mul,← Nat.cast_mul,ra,sb] at e
    exact e
  have eq := critical_eq hr hs hk
  rw [ht,h] at eq
  have he : (d:ℝ)*log ((r+s).choose r) = (((d-1)*g:ℕ):ℝ)*total a b := by
    rw [Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_one]
    linarith only [eq]
  have z := of_log_ratio ha hb (Nat.choose_pos (by omega)) he
  have hm : 0 < (d-1)*g := Nat.mul_pos (by omega) hg
  obtain ⟨a1,b1⟩ := ratio_coprime ha hb hm cop z
  have ers : s = r := by rw [a1] at ra; rw [b1] at sb; exact sb.symm.trans ra
  rw [ers] at hk z
  rw [a1,b1] at z
  simp only [one_pow,mul_one,one_add_one_eq_two] at z
  exact central_not_power (by omega : 2 ≤ r) (by omega : 0 < d) z
end
end Occupy
