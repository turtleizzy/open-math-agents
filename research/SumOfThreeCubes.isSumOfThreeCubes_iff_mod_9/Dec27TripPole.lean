import Dec27TripEffective

/-! A restriction on the remaining split denominator from the slope identity. -/
namespace ThreeCubesResearch.NormPell.Trip
namespace Return

variable {n A h J b g k S W : ℤ} {a s w : ℚ} (r : Contact n a s w S W)
include r

theorem Contact.chord :
    3*a^3*s*W=w*((a^3-2*n)*S+2*(a^3+n)*s) := by
  apply mul_left_cancel₀ r.regular
  linear_combination s*r.sub+slope (n:ℚ) a s w-w*(a^3-2*n)*r.add

theorem Contact.pole_divides (ha : a*h=A) (hw : w*k=g) (hj : s*h*b=J)
    (hc : IsCoprime J b) (hg : IsCoprime g b) (hb : b∣k) : b∣2*(A^3+n*h^3) := by
  have e : 3*(A:ℚ)^3*W*J*k=(g:ℚ)*
      ((A^3-2*(n:ℚ)*h^3)*h*b*S+2*(A^3+(n:ℚ)*h^3)*J) := by
    rw [←ha,←hw,←hj]
    linear_combination (h:ℚ)^4*k*b*r.chord
  have q : 3*A^3*W*J*k=g*((A^3-2*n*h^3)*h*b*S+2*(A^3+n*h^3)*J) := by
    exact_mod_cast e
  apply (hg.mul_left hc).symm.dvd_of_dvd_mul_right
  obtain ⟨t,ht⟩ := hb
  refine ⟨3*A^3*W*J*t-g*(A^3-2*n*h^3)*h*S,?_⟩
  linear_combination -q+3*A^3*W*J*ht

theorem Contact.pole :
    ((s*a.den).den:ℤ) ∣ 2*(a.num^3+n*(a.den:ℤ)^3) := by
  have hd : ((s*a.den).den:ℤ)∣w.den := by exact_mod_cast (denominator r.source).1
  refine r.pole_divides (by simp) (g:=w.num) (by simp)
    ?_ (s*a.den).isCoprime_num_den (w.isCoprime_num_den.of_isCoprime_of_dvd_right hd) hd
  simp

#print axioms Contact.pole

end Return
end ThreeCubesResearch.NormPell.Trip
