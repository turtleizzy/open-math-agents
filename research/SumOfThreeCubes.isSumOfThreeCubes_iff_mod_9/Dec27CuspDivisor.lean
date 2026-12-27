import Dec27CuspIntegral

/-! Two divisibility conditions independent of the real square test. -/

namespace ThreeCubesResearch.Cusp
variable {a b d n S z p q : ℤ}

theorem divisor (hd : a^3-n = 3*d) (hb : b^2=d*z)
    (hs : (a^2-2*b)*S=a^3-2*d-b*z) : a^2-2*b ∣ (a^3-4*n)^2 := by
  refine ⟨9*(a^4+2*a^2*b+4*b^2-8*d*S),?_⟩
  linear_combination 72*d*hs + 72*b*hb - 8*(a^3+2*n-6*d)*hd

theorem denominator (hn : a^3-n=3*z*p^2)
    (hs : (a^2-2*z*p*q)*S=a^3-2*z*p^2-z*p*q*(z*q^2)) :
    a^2-2*z*p*q ∣ n*(z*q^3-2*a*q+2*p) := by
  refine ⟨a*(z*q^3-2*a*q+2*p)-(2*a*q-3*p)*(S-a),?_⟩
  linear_combination -(z*q^3-2*a*q+2*p)*hn + (2*a*q-3*p)*hs

#print axioms divisor
#print axioms denominator
end ThreeCubesResearch.Cusp
