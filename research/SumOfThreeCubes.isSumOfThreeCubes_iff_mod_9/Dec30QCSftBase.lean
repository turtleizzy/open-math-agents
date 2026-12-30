import CubicValueCRT
import BinaryCubicSurjectivity

/-! A monic binary cubic that has shifted companion factors. -/
namespace ThreeCubesResearch.QC

namespace Sft

open CubicPath PrimeDenominatorForms CubicValueCRT

variable {n b k m t s : ℤ} {p : ℕ}

def C (k : ℤ) : Point ℤ := ![1, 3*(k^2-2*k-1), 3*(3*k+1), -1]

def G {R : Type*} [CommRing R] (k t s : R) :=
  (t-s)^3+3*k*t*s*((k-2)*t+3*s)

theorem formula {R : Type*} [CommRing R] (k t s : R) :
    G k t s = (t-2*s)^3+((k-1)*t+2*s)^3+((1-k)*t-s)^3 := by
  unfold G
  ring

theorem val (k t s : ℤ) : value (C k) t s = G k t s := by
  simp [value,C,form,G]
  ring

theorem scaleG {R : Type*} [CommRing R] (k t s a : R) :
    G k (a*t) (a*s)=G k t s*a^3 := by
  unfold G
  ring

theorem diag (k : ℤ) : G k 1 1=3*k*(k+1) := by
  unfold G
  ring

theorem anti (k : ℤ) : G k (-1) 1=3*(k^2-5*k)-8 := by
  unfold G
  ring

theorem axis {R : Type*} [CommRing R] (k t : R) : G k t 0=t^3 := by simp [G]

theorem no_root (hk : 1 < |k|) (hs : s ≠ 0) : G k t s ≠ 0 := by
  intro bad
  obtain ⟨g,x,y,hg,hc,rfl,rfl⟩ := Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_right t hs)
  rw [mul_comm x,mul_comm y,scaleG] at bad
  have h := (mul_eq_zero.mp bad).resolve_right
    (pow_ne_zero _ (show (g:ℤ) ≠ 0 by exact_mod_cast hg.ne'))
  have c : IsCoprime x y := Int.isCoprime_iff_gcd_eq_one.mpr hc
  have dx : x ∣ y^3 := by
    refine ⟨x^2+3*(k^2-2*k-1)*x*y+3*(3*k+1)*y^2,?_⟩
    unfold G at h
    linear_combination -h
  have dy : y ∣ x^3 := by
    refine ⟨y^2-3*(k^2-2*k-1)*x^2-3*(3*k+1)*x*y,?_⟩
    unfold G at h
    linear_combination h
  have h₁ : G k 1 1 ≠ 0 := by
    rw [diag]
    rw [lt_abs] at hk
    exact mul_ne_zero (mul_ne_zero (by decide) (by omega)) (by omega)
  have h₂ : G k (-1) 1 ≠ 0 := by rw [anti]; omega
  have h₃ (x : ℤ) : G k (-x) (-1) = -G k x 1 := by unfold G; ring
  rcases Int.isUnit_iff.mp (c.pow_right.isUnit_of_dvd dx) with rfl|rfl <;>
    rcases Int.isUnit_iff.mp (c.symm.pow_right.isUnit_of_dvd dy) with rfl|rfl
  · exact h₁ h
  · exact h₂ (neg_eq_zero.mp (by rw [←h₃,neg_neg]; exact h))
  · exact h₂ h
  · exact h₁ (neg_eq_zero.mp (by rw [←h₃]; exact h))

theorem irred (hk : 1 < |k|) :
    Irreducible (polynomial 1 (3*(k^2-2*k-1)) (3*(3*k+1)) (-1)) := by
  apply irred_of_nonzero (by decide)
  intro x y hy
  have h := no_root (k:=k) (t:=x) hk hy
  rw [←val] at h
  exact h

#print axioms formula
#print axioms no_root
#print axioms irred

end Sft

end ThreeCubesResearch.QC
