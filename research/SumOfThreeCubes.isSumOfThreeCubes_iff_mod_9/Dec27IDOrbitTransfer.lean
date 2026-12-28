import Dec27IDOrbitPoint

/-! A rational map from the split cubic to three cubes. -/
namespace ThreeCubesResearch.ID.Orbit.Transfer

variable {F : Type} [CommRing F]
def T (m a d : F) := 216*m^2+108*a*d^2*m+9*a^2*d^4-d^6

theorem identity (m p q : F) :
    64*m*(3*(3*m+(p+q)*(p-q)^2))^3-
    64*(-(p-q)^2*(p^2+p*q+q^2))^3-T m (p+q) (p-q)^2 =
    432*(p-q)^6*(p*q*(p+q)-m)^2 := by
  unfold T
  ring

variable {n p q r h k s z : ℤ}

theorem integral (hc : p*q*(p+q)-r^3=n*h^3)
    (hk : k=3*n*h^3+(p+q)*(p-q)^2)
    (hne : (p-q)*r*(3*h*k)≠0)
    (hs : h*k*s=(p-q)^2*r^2)
    (hz : 3*h*k*z= -(p-q)^2*(p^2+p*q+q^2))
    (hq : s ∣ n-z^3) :
    ∃ x y : ℤ, x+y=s ∧ x^3+y^3+z^3=n := by
  have he : 64*n*(3*h*k)^3-64*(3*h*k*z)^3-T (n*h^3) (p+q) (p-q)^2 =
      432*((p-q)*r)^6 := by
    have hi := identity (n*h^3) p q
    rw [show p*q*(p+q)-n*h^3=r^3 by linear_combination hc,
      show 3*(n*h^3)+(p+q)*(p-q)^2=k by linear_combination -hk] at hi
    rw [hz]
    linear_combination hi
  have he' : 64*(n:ℚ)*((3*h*k:ℤ):ℚ)^3-64*(((3*h*k:ℤ):ℚ)*z)^3-
      ((T (n*h^3) (p+q) (p-q):ℤ):ℚ)^2=432*(((p-q)*r:ℤ):ℚ)^6 := by
    exact_mod_cast he
  apply decode (d:=((3*h*k:ℤ):ℚ)) (r:=(((p-q)*r:ℤ):ℚ))
      (h:=((T (n*h^3) (p+q) (p-q):ℤ):ℚ)/8) _ _ _ hq
  · exact_mod_cast hne
  · have h : 3*h*k*s=3*((p-q)*r)^2 := by linear_combination 3*hs
    exact_mod_cast h
  · linear_combination he'/16

#print axioms identity
#print axioms integral

end ThreeCubesResearch.ID.Orbit.Transfer
