import Mathlib

/-! A fixed twist bounds a rank-two grid when the common
nonconstant direction is pure. For unit twists there is an exact vanishing. -/
namespace ThreeCubesResearch.ID.GridCut

theorem discriminant {a s B C T u v m d : ℤ}
    (hu : a*C+s*T=u) (hv : a*T+s*B+3*m*s*C=v)
    (hd : 4*B*C=T^2+3*d^2) :
    3*s^2*d^2 = 3*a^2*C^2-2*a*u*C-u^2+4*v*s*C-12*m*s^2*C^2 := by
  linear_combination (-3*a*C-s*T-u)*hu + 4*s*C*hv - s^2*hd

theorem gap {a s B C T k d : ℤ} (hs : s≠0)
    (hu : a*C+s*T=0) (hv : a*T+s*B=k)
    (hd : 4*B*C=T^2+3*d^2) :
    3*a*(d^2-T^2) = -4*k*T := by
  apply mul_left_cancel₀ hs
  linear_combination 4*s*B*hu - 4*s*T*hv - a*s*hd

theorem factors {a T k d : ℤ} (h : 3*a*(d^2-T^2) = -4*k*T) :
    (3*a*T-2*k-3*a*d)*(3*a*T-2*k+3*a*d)=4*k^2 := by
  linear_combination (-3*a)*h

private theorem abs_factor {x y k : ℤ} (hk : k≠0) (h : (x-y)*(x+y)=4*k^2) :
    |x| ≤ 4*k^2 := by
  have hpos : 0<4*k^2 := by positivity
  have hd : x-y ∣ 4*k^2 := ⟨x+y,h.symm⟩
  have he : x+y ∣ 4*k^2 := ⟨x-y,by rw [mul_comm (x+y),h]⟩
  have h1 := Int.le_of_dvd hpos hd
  have h2 := Int.le_of_dvd hpos he
  have h3 := Int.le_of_dvd hpos (neg_dvd.mpr hd)
  have h4 := Int.le_of_dvd hpos (neg_dvd.mpr he)
  rw [abs_le]
  omega

theorem product_bound {a s B C T k d : ℤ} (hs : s≠0) (hk : k≠0)
    (hu : a*C+s*T=0) (hv : a*T+s*B=k)
    (hd : 4*B*C=T^2+3*d^2) :
    3*|a*T| ≤ 4*k^2+2*|k| ∧ 3*|s*B| ≤ 4*k^2+|k| := by
  have h := abs_factor hk (factors (gap hs hu hv hd))
  rw [mul_assoc,abs_le] at h
  have h1 := le_abs_self k
  have h2 := neg_le_abs k
  constructor <;> rw [←abs_of_pos (by decide : (0:ℤ)<3),←abs_mul,abs_le] <;> omega

theorem unit {a s B C T d : ℤ} (hu : a*C+s*T=0) (hv : a*T+s*B=1)
    (hd : 4*B*C=T^2+3*d^2) :
    a=0 ∨ C=0 := by
  by_cases hs : s=0
  · simp [hs] at hu
    exact hu
  have h := gap hs hu hv hd
  rw [mul_assoc,show -4*(1:ℤ)= -4 by decide] at h
  have ht : 3 ∣ T := by omega
  have hp := (product_bound hs (by decide) hu hv hd).1
  rw [abs_one,one_pow] at hp
  have h1 := le_abs_self (a*T)
  have h2 := neg_le_abs (a*T)
  have hq : 3 ∣ a*T := dvd_mul_of_dvd_right ht _
  have hz : a*T=0 := by omega
  rcases mul_eq_zero.mp hz with ha|hT
  · exact Or.inl ha
  · simp [hT] at hu
    exact hu

#print axioms discriminant
#print axioms product_bound
#print axioms unit
end ThreeCubesResearch.ID.GridCut
