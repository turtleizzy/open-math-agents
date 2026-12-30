import Dec30QCBoxSquare
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Coprime.Lemmas

/-! A prime away from three divides every nondegenerate primitive Eisenstein norm. -/
namespace ThreeCubesResearch.QC

namespace Norm

def D (a b : ℤ) := a^2+a*b+b^2

def E (a b : ℤ) := 2*a^2-a*b+2*b^2

theorem primitive {p a b : ℤ} (hp : Prime p) (hc : IsCoprime a b)
    (hd : p ∣ D a b) :
    IsCoprime p a ∧ IsCoprime p b ∧ IsCoprime p (a+b) := by
  have ha : IsCoprime p a := by
    rw [hp.coprime_iff_not_dvd]
    intro h
    have h' : p ∣ b^2 := by
      rw [show b^2 = D a b - a*(a+b) by unfold D;ring]
      exact dvd_sub hd (dvd_mul_of_dvd_left h _)
    exact hp.not_isUnit (hc.isUnit_of_dvd' h (hp.dvd_of_dvd_pow h'))
  have hb : IsCoprime p b := by
    rw [hp.coprime_iff_not_dvd]
    intro h
    have h' : p ∣ a^2 := by
      rw [show a^2 = D a b - b*(a+b) by unfold D;ring]
      exact dvd_sub hd (dvd_mul_of_dvd_left h _)
    exact hp.not_isUnit (hc.isUnit_of_dvd' (hp.dvd_of_dvd_pow h') h)
  refine ⟨ha,hb,hp.coprime_iff_not_dvd.mpr ?_⟩
  intro h
  apply hp.coprime_iff_not_dvd.mp (ha.mul_right hb)
  rw [show a*b = (a+b)^2-D a b by unfold D;ring]
  exact dvd_sub (dvd_pow h (by decide : 2 ≠ 0)) hd

theorem not_nine {a b : ℤ} (hc : IsCoprime a b) : ¬9 ∣ D a b := by
  intro h
  have h₃ : (3:ℤ) ∣ D a b := dvd_trans (by decide : (3:ℤ) ∣ 9) h
  have hp : Prime (3:ℤ) := Int.prime_iff_natAbs_prime.mpr Nat.prime_three
  obtain ⟨ha,hb,_⟩ := primitive hp hc h₃
  have h₄ : 3 ∣ a-b := by
    apply hp.dvd_of_dvd_pow (n:=2)
    rw [show (a-b)^2 = D a b - 3*(a*b) by unfold D;ring]
    exact dvd_sub h₃ (dvd_mul_right _ _)
  have h₅ : 9 ∣ 3*(a*b) := by
    rw [show 3*(a*b) = D a b - (a-b)^2 by unfold D;ring]
    exact dvd_sub h (pow_dvd_pow_of_dvd h₄ 2)
  exact hp.coprime_iff_not_dvd.mp (ha.mul_right hb)
    ((mul_dvd_mul_iff_left (by norm_num : (3:ℤ) ≠ 0)).mp h₅)

theorem large {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hs : a+b ≠ 0) (ht : a ≠ b) (hu : a+2*b ≠ 0) (hv : 2*a+b ≠ 0) :
    3 < D a b := by
  by_contra! h
  unfold D at h
  have ha' : a^2 < 4 := by nlinarith [sq_pos_of_ne_zero hu]
  have hb' : b^2 < 4 := by nlinarith [sq_pos_of_ne_zero hv]
  have a₀ : -2 < a := by nlinarith
  have a₁ : a < 2 := by nlinarith
  have b₀ : -2 < b := by nlinarith
  have b₁ : b < 2 := by nlinarith
  omega

private theorem choose_prime {m : ℤ} (hm : 1 < m) : ∃ p : ℕ, Nat.Prime p ∧ (p:ℤ) ∣ m := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show m.natAbs ≠ 1 by omega)
  exact ⟨p,hp,Int.natAbs_dvd_natAbs.mp (by rw [Int.natAbs_natCast];exact hd)⟩

theorem away_three {a b : ℤ} (hc : IsCoprime a b) (h : 3 < D a b) :
    ∃ p : ℕ, Nat.Prime p ∧ p ≠ 3 ∧ (p:ℤ) ∣ D a b := by
  by_cases h₃ : 3 ∣ D a b
  · obtain ⟨r,hr⟩ := h₃
    obtain ⟨p,hp,hd⟩ := choose_prime (show 1 < r by omega)
    refine ⟨p,hp,?_,by rw [hr];exact dvd_mul_of_dvd_right hd _⟩
    intro e
    subst p
    apply not_nine hc
    rw [hr]
    exact mul_dvd_mul (dvd_refl (3:ℤ)) hd
  · obtain ⟨p,hp,hd⟩ := choose_prime (show 1 < D a b by omega)
    exact ⟨p,hp,by rintro rfl;exact h₃ hd,hd⟩

#print axioms primitive
#print axioms away_three

end Norm

end ThreeCubesResearch.QC
