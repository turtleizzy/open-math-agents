import Dec30NXCriterion

/-! The three cubic traces satisfy all three cross product identities on the entire isotropic cone. -/

namespace ThreeCubesResearch.NX
open NormGrid EisensteinResidual FX.Unitary

set_option maxHeartbeats 2000000

section

variable {R : Type*} [CommRing R]

theorem minors {w t A B C a b c : R} (p q : R)
    (s : w+t+1=0) (r : w*t=1) (u : A*a+B*c+C*b=0) :
    Edge w t A B C a b c
      (p*rx w t a b c+q*rx t w A B C)
      (p*ry w t a b c+q*ry t w A B C)
      (p*rz w t a b c+q*rz t w A B C) (gate w t A B C a b c*p) := by
  have te : t= -1-w := by linear_combination s
  subst t
  have e : w^2+w+1=0 := by linear_combination -r
  simp only [gate,rx,ry,rz]
  constructor
  · linear_combination
      (-A^3*C^2*q-A^2*B^2*C*q-A*B*a*b*c*p+A*C*a^2*c*p+
        2*B^3*C^2*q+B^2*a^2*c*p+B*C*a^2*b*p-2*B*C*b^2*c*p)*e+
      (c*p*(w-1)*(-B*b+C*a))*u
  · linear_combination
      (A^3*B*C*q-A^2*C^3*q-A*B*b*c^2*p-A*C*a^2*b*p+2*A*C*b^2*c*p+
        B^2*a*c^2*p-B*C*a*b*c*p+C^2*a^2*c*p-C^2*a*b^2*p)*e-
      p*(-2*B*a*c*w-B*a*c+C*a*b*w-C*a*b+C*c^2*w+2*C*c^2)*u
  · linear_combination
      (A^4*C*q+A^2*B*C^2*q-A^2*a^2*c*p+A^2*a*b^2*p-2*A*B^3*C*q-
        A*B*a^2*b*p+A*C*b^3*p+B^2*a*b*c*p-B*C*a^2*c*p)*e+
      p*(-A*a*c*w+A*a*c-2*A*b^2*w-A*b^2+2*B*a*b*w+B*a*b+C*b*c*w-C*b*c)*u

end

theorem chart {v : Vec Eis} (p : Eis) (u : zeroLine v) :
    Edge W (star W) v.r v.s v.t (star v.r) (star v.s) (star v.t)
      (triples v p).r (triples v p).s (triples v p).t (modulus v*p) := by
  rw [cast_rx,cast_ry,cast_rz]
  exact minors p (star p) Wtrace Wnorm u

#print axioms minors
#print axioms chart

end ThreeCubesResearch.NX
