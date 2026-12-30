import Dec30SecFiber

/-! The two missing coefficients give square divisibilities at both ends of the inverse polynomial. -/
namespace ThreeCubesResearch.SecantMap

set_option maxHeartbeats 950000

def top {R : Type*} [CommRing R] (s u : R) := 2*(s^3+4*u^3)
def low {R : Type*} [CommRing R] (n s : R) := 2*n^3*(4*n-s^3)
def mid {R : Type*} [CommRing R] (n s l u a b : R) :=
  -6*u*n^3*b^5+n^2*(9*l*s^2+10*n-3*s^3)*a*b^4-
  12*u^2*n^2*a^2*b^3-12*u*n^2*a^3*b^2+
  n*(10*u^3+9*l*s^2+3*s^3)*a^4*b-6*u^2*n*a^5

theorem clear (n s l u a b : ℚ) (hb : b≠0) :
    b^9*fiber n s l u (a/b)=
      top s u*a^9+a^2*b^2*mid n s l u a b+low n s*b^9 := by
  unfold top low mid fiber
  field_simp
  ring

theorem reduced {n s l u : ℤ} {z : ℚ} (hz : fiber (n:ℚ) s l u z=0) :
    top s u*z.num^9+z.num^2*(z.den:ℤ)^2*mid n s l u z.num z.den+
      low n s*(z.den:ℤ)^9=0 := by
  have hb : (z.den:ℚ)≠0 := by exact_mod_cast z.den_ne_zero
  have h := (clear n s l u z.num z.den hb).symm
  rw [Rat.num_div_den,hz,mul_zero] at h
  unfold top low mid at h ⊢
  exact_mod_cast h

theorem squares {n s l u : ℤ} {z : ℚ} (hz : fiber (n:ℚ) s l u z=0) :
    z.num^2 ∣ low n s ∧ (z.den:ℤ)^2 ∣ top s u := by
  have h := reduced (n:=n) (s:=s) (l:=l) (u:=u) hz
  constructor
  · apply (z.isCoprime_num_den.pow_left.pow_right (n:=9)).dvd_of_dvd_mul_right
    refine ⟨-top s u*z.num^7-(z.den:ℤ)^2*mid n s l u z.num z.den,?_⟩
    linear_combination h
  · apply (z.isCoprime_num_den.symm.pow_left.pow_right (n:=9)).dvd_of_dvd_mul_right
    refine ⟨-z.num^2*mid n s l u z.num z.den-low n s*(z.den:ℤ)^7,?_⟩
    linear_combination h

theorem image_squares {n s l u : ℤ} {z : ℚ} (hs : s≠0)
    (hi : ImageAt n s l u z) :
    z.num^2 ∣ 2*n^3*(4*n-s^3) ∧ (z.den:ℤ)^2 ∣ 2*(s^3+4*u^3) :=
  squares (n:=n) (s:=s) (l:=l) (u:=u)
    (fiber_zero (by exact_mod_cast hs) hi)

#print axioms image_squares

end ThreeCubesResearch.SecantMap
