import Mathlib

/-! An elementary height bound for the opposite secant.
Here a/b = s/(m+2) and D = 3s²-d² on a scaled integral input. -/
namespace ThreeCubesResearch.ID.Opposite.Height

structure Row (n a b s D : ℤ) : Prop where
  bne : b≠0
  dne : D≠0
  level : (2*b*s-a)*D=6*a*s^2+12*b*n

def K (a b s D : ℤ) := 2*b*D-6*a*s

variable {n a b s D T : ℤ}

theorem Row.first (h : Row n a b s D) : s*K a b s D=a*D+12*b*n := by
  unfold K
  linear_combination h.level

theorem Row.second (h : Row n a b s D) :
    s*(K a b s D*D-36*a*n)=a*D^2+6*n*K a b s D := by
  unfold K
  linear_combination D*h.level

theorem Row.divisor (h : Row n a b s D) : 2*b*s-a ∣ 3*(a^3+8*b^3*n) := by
  exact ⟨2*b^2*D-3*a*(2*b*s+a),by linear_combination -2*b^2*h.level⟩

theorem Row.size (h : Row n a b s D) (hn : a^3+8*b^3*n≠0)
    (ha : |a|≤T) (ht : |n|≤T) (hT : 1≤T) :
    |s|≤14*T^3*|b|^2 := by
  have hb : 1≤|b| := by have := abs_pos.mpr h.bne; omega
  have h1 := Int.le_of_dvd (abs_pos.mpr (mul_ne_zero (by decide : (3:ℤ)≠0) hn))
    ((abs_dvd_abs ..).mpr h.divisor)
  have h2 := abs_sub_abs_le_abs_sub (2*b*s) a
  have h3 := abs_add_le (a^3) (8*b^3*n)
  rw [abs_mul,abs_of_pos (by decide : (0:ℤ)<3)] at h1
  rw [abs_mul,abs_mul,abs_of_pos (by decide : (0:ℤ)<2)] at h2
  rw [abs_pow,abs_mul,abs_mul,abs_pow,abs_of_pos (by decide : (0:ℤ)<8)] at h3
  have h4 : |a|^3≤T^3*|b|^3 := by
    have hu : T≤T*|b| := by nlinarith
    rw [←mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (ha.trans hu) _
  have h5 : |n|≤T^3 := ht.trans (le_self_pow₀ hT (by decide : (3:ℕ)≠0))
  have h6 : |a|≤T^3*|b|^3 :=
    (ha.trans (le_self_pow₀ hT (by decide : (3:ℕ)≠0))).trans
      (by nlinarith [one_le_pow₀ (n:=3) hb,show 0≤T^3 by positivity])
  apply le_of_mul_le_mul_left _ (show 0<2*|b| by omega)
  linarith only [h1,h2,h3,h4,h6,mul_le_mul_of_nonneg_left h5
    (show 0≤|b|^3 by positivity)]

theorem Row.balance (h : Row n a b s D) (ha : |a|≤T) (ht : |n|≤T)
    (hT : 1≤T) (hs : 24*T≤|s|) :
    |b| * |D|≤12*T*|s| := by
  have hb : 1≤|b| := by have := abs_pos.mpr h.bne;omega
  have hd : 1≤|D| := by have := abs_pos.mpr h.dne;omega
  have h1 : |b| * |s|≤|2*b*s-a| := by
    have hi := abs_sub_abs_le_abs_sub (2*b*s) a
    rw [abs_mul,abs_mul,abs_of_pos (by decide : (0:ℤ)<2)] at hi
    nlinarith [abs_nonneg s]
  have h2 := mul_le_mul_of_nonneg_right h1 (abs_nonneg D)
  rw [←abs_mul (2*b*s-a),h.level] at h2
  have h3 := abs_add_le (6*a*s^2) (12*b*n)
  simp only [abs_mul,abs_pow,abs_of_pos (by decide : (0:ℤ)<6),
    abs_of_pos (by decide : (0:ℤ)<12)] at h3
  have h4 : 24*|b| * |n|≤|b| * |s| * |D| := by
    have hh : 24*|n|≤|s| * |D| := by nlinarith [abs_nonneg s]
    linarith only [mul_le_mul_of_nonneg_left hh (abs_nonneg b)]
  apply le_of_mul_le_mul_left _ (show 0 < |s| by omega)
  linarith only [h2,h3,h4,mul_le_mul_of_nonneg_right ha (sq_nonneg |s|)]

#print axioms Row.first
#print axioms Row.second
#print axioms Row.divisor
#print axioms Row.size
#print axioms Row.balance

end ThreeCubesResearch.ID.Opposite.Height
