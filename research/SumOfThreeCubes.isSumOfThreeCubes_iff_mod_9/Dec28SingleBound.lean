import Dec28SingleResidue
import Dec28RelativeWindow

/-! A size restriction on every possible exact return in the relative window. -/
namespace ThreeCubesResearch.CubicBalance

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer

variable {n C D r t Y d L : ℤ} {U : Vec ℤ} {V T : Eis}

theorem Data.constant_ne (h : Data n C D U) (hd : 2≤D) (y : ℤ) :
    W n C D - D^3*y≠0 := by
  intro e
  have dv : D∣C^3 := ⟨D^2*(n+y),by unfold W at e;linear_combination e⟩
  have z : D∣(1:ℤ) := by
    obtain ⟨u,v,g⟩ := h.cop.pow_right (n:=3)
    rw [←g]
    exact dvd_add (dvd_mul_left ..) (dvd_mul_of_dvd_right dv _)
  have := Int.le_of_dvd (by decide : (0:ℤ)<1) z
  omega

theorem Data.constant_bound (h : Data n C D U) (q : (|n| +2)*D<C)
    (p : 2≤L) (hw : Near L (D^3*T.norm*(T.re+T.im)) (C^3)) :
    |W n C D-D^3*f T| <A n C D := by
  have pd := h.dpos
  have pc := h.cpos
  have z : 4*|n| *D^3<C^3 := by
    have h₁ : 4*|n|≤(|n| +2)^3 := by
      nlinarith [abs_nonneg n,sq_nonneg |n|,pow_nonneg (abs_nonneg n) 3]
    have h₂ := pow_lt_pow_left₀ q (by positivity) (by decide : (3:ℕ)≠0)
    rw [mul_pow] at h₂
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h₁ (by positivity)) h₂
  have e : 2*|D^3*T.norm*(T.re+T.im)-C^3| <C^3 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right p (abs_nonneg _)) hw.bound
  have u := mul_le_mul_of_nonneg_right (neg_le_abs n) (show 0≤D^3 by positivity)
  have v := le_abs_self (D^3*T.norm*(T.re+T.im)-C^3)
  have w := neg_le_abs (D^3*T.norm*(T.re+T.im)-C^3)
  rw [W,A,f_eq,abs_lt]
  constructor <;> linarith

theorem Row.short (w : Row n C D (A n C D*t) Y d T V U) (h : Data n C D U)
    (hd : 2≤D) (q : (|n| +2)*D<C)
    (p : 2≤L) (hw : Near L (D^3*T.norm*(T.re+T.im)) (C^3))
    (e : d=(T*V).re+(T*V).im) :
    |t|≤|W n C D-D^3*f T| ∧ |W n C D-D^3*f T| <A n C D := by
  have dv := w.necessary h.anonzero (m:=t) dvd_rfl e
  exact ⟨Int.le_of_dvd (abs_pos.mpr (h.constant_ne hd _)) (by simpa using dv),
    h.constant_bound q p hw⟩

#print axioms Row.short

end ThreeCubesResearch.CubicBalance
