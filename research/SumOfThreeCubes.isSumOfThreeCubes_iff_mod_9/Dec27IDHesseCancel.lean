import Dec27IDHesseTerms

/-! Two further cancellations in the Hesse-factor obstruction. -/

namespace ThreeCubesResearch.IDHesse

theorem j_identity (n h u s t : ℚ) (hs : s ≠ 0) (ht : t ≠ 0) :
    let D := (n+t^3)/(s*t^2)
    let E := s/t
    let v := t*(D+E+1)
    let R := t*(E^2+E+1)
    let B := u*E+n*D+2*h*n*v+6*n
    u*R+n^2*(1/t^2+2*h/t+4*h^2)+n*v =
    B*(s+t)-2*h*n*s^2-5*n*s+4*h^2*n^2-2*h*n^2/s+u*t-6*n*t-
      2*h*n*(2*s*t+2*t^2+t^3/s) := by
  dsimp
  field_simp
  ring

variable {R : Type*} [CommRing R]

theorem c_identity (n h r w : R) :
    let U := -n^2-2*h*n^2*r*w^2+r^2*(r-6*n)*w^3
    let W := 2*h*n+r*w-4*h^2*n^2*w^2+2*h*r*(r-8*n)*w^3
    U*(W^2+16*h^3*n^3*w^2)+4*h^2*n^4+8*h^3*n^4*r*w^2+2*n^2*W*r*w =
    n^2*r^2*w^2 + (64*h^2*n^4-40*h^2*n^3*r+4*h^2*n^2*r^2)*r*w^3 -
    16*h^4*n^6*w^4 + r*w^4*(
      2*h*n*r^2*(-13*n + 2*r)
      + w*(-128*h^3*n^5 + 160*h^3*n^4*r - 16*h^3*n^3*r^2 - 6*n*r^3 + r^4)
      + w^2*4*h^2*n*(-8*h^3*n^5 - 64*n^3*r + 140*n^2*r^2 - 33*n*r^3 + 2*r^4)
      + w^3*4*h*r*(-88*h^3*n^5 + 12*h^3*n^4*r + 48*n^2*r^2 - 14*n*r^3 + r^4)
      - w^4*8*h^3*n^2*r^2*(-20*n + 3*r)*(-8*n + r)
      + w^5*4*h^2*r^3*(-8*n + r)^2*(-6*n + r)) := by
  dsimp
  ring

theorem quadratic_branch (L D E n P Q d f g : R)
    (he : D*E=n*L^3+1)
    (hR : E^2+E+1=L*(P*E+Q*L+d))
    (hv : D+E+1=L*(g*(E-P*L)+f)) (hq : g*Q=n) :
    L*((d*g-Q)*L+(f-P-g)*E-d-g) = 0 := by
  linear_combination he + (1-g*L)*hR - E*hv - L^3*hq

#print axioms j_identity
#print axioms c_identity
#print axioms quadratic_branch

end ThreeCubesResearch.IDHesse
