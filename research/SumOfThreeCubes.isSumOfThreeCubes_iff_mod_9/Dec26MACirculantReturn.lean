import Dec26MACirculant

/-! Two circulant norms give an integral three-cube solution under two
explicit linear divisibility conditions. The plane Hessian may be nonsplit. -/
namespace ThreeCubesResearch.Circulant

section
variable {K : Type*} [CommRing K] {a e s t : K}

def left (a e s t r : K) := s*J a e s+a*(D a e s-t*r)
def mid (a e s t r : K) := a*E a e s+s*t*r
def right (a e s t r : K) := D a e s*r-a*t^2
def level (a e t r : K) := N r a t-e^3

theorem linear (a e s t r : K) :
    a*left a e s t r+e*mid a e s t r+t*right a e s t r=a*(N a e s-t^3) ∧
    s*left a e s t r+a*mid a e s t r=J a e s^2 ∧
    e*left a e s t r+s*mid a e s t r=J a e s*(t*r-D a e s) := by
  unfold left mid right D E J N
  exact ⟨by ring,by ring,by ring⟩

set_option maxHeartbeats 1000000 in
theorem identity (hn : N a e s=t^3) (r : K) :
    left a e s t r^3+mid a e s t r^3+right a e s t r^3=
      J a e s^3*level a e t r := by
  unfold left mid right D E J level
  unfold N at hn ⊢
  linear_combination ((a^2-e*s)^3+e^3*s^3+s^6-3*a*e*s^4+
    a^3*(r^3+s^3+t^3)-r^3*s^3-3*a^2*(a^2-e*s)*r*t)*hn

theorem discriminant (hn : N a e s=t^3) :
    (a^3+t^3-e^3)^2-4*(a*t)^3=(s^2-4*a*e)*J a e s^2 := by
  unfold J
  rw [mul_pow,←hn]
  unfold N
  ring

theorem rank_one {b c : K} (h : b*c=a*e)
    (hprod : (a^3+b^3)*(a^3+c^3)=(a*t)^3) :
    a^3*N a e (b+c)=a^3*t^3 := by
  unfold N
  linear_combination hprod+
    (3*a^3*(b+c)-((b*c)^2+b*c*a*e+(a*e)^2))*h

end

variable {a e s t n r : ℤ}

theorem integral (hn : N a e s=t^3) (hj : J a e s≠0) (he : level a e t r=n)
    (hl : J a e s ∣ left a e s t r) (hr : J a e s ∣ right a e s t r) :
    SumOfThreeCubes.IsSumOfThreeCubes n := by
  obtain ⟨X,hX⟩ := hl
  obtain ⟨Z,hZ⟩ := hr
  have h := identity hn r
  rw [he,hX,hZ] at h
  have hm : mid a e s t r^3=J a e s^3*(n-X^3-Z^3) := by linear_combination h
  obtain ⟨Y,hY⟩ := (Int.pow_dvd_pow_iff (by decide : 3≠0)).mp
    (show J a e s^3∣mid a e s t r^3 from ⟨_,hm⟩)
  rw [hY] at h
  exact ⟨X,Y,Z,by apply mul_left_cancel₀ (pow_ne_zero 3 hj);linear_combination -h⟩

theorem coprime (hn : N a e s=t^3) (hj : J a e s≠0) (he : level a e t r=n)
    (ha : IsCoprime (J a e s) a) (hl : J a e s ∣ left a e s t r) :
    SumOfThreeCubes.IsSumOfThreeCubes n := by
  have h := (linear a e s t r).2.1
  have hm : J a e s ∣ mid a e s t r := by
    apply ha.dvd_of_dvd_mul_left
    rw [show a*mid a e s t r=J a e s^2-s*left a e s t r by linear_combination h]
    exact dvd_sub (dvd_pow_self _ (by decide : 2≠0)) (dvd_mul_of_dvd_right hl _)
  apply integral hn hj he hl
  apply (Int.pow_dvd_pow_iff (by decide : 3≠0)).mp
  rw [show right a e s t r^3=J a e s^3*level a e t r-
      left a e s t r^3-mid a e s t r^3 by linear_combination identity hn r]
  exact dvd_sub (dvd_sub (dvd_mul_right _ _) (pow_dvd_pow_of_dvd hl 3))
    (pow_dvd_pow_of_dvd hm 3)

#print axioms linear
#print axioms identity
#print axioms discriminant
#print axioms rank_one
#print axioms integral
#print axioms coprime
end ThreeCubesResearch.Circulant
