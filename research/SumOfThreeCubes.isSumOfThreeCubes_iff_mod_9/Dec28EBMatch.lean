import Dec28EBBounds

namespace ThreeCubesResearch.QuadraticContact

open Polynomial

theorem match_low {a b c m f g σ L K H : ℚ}
    (r : ∀ t : ℚ, (a*t^2+b*t+c)^3+(m*t^2+f*t+g)^3=
      L*(1+t+t^2)+H*t^3+K*t^3*(t+σ)^3) :
    L=c^3+g^3 ∧ 3*(c^2*b+g^2*f)=L ∧
      3*(c^2*a+g^2*m+c*b^2+g*f^2)=L ∧ K=a^3+m^3 := by
  have h (t : ℚ) :
      c^3+g^3-L+(3*(c^2*b+g^2*f)-L)*t+
      (3*(c^2*a+g^2*m+c*b^2+g*f^2)-L)*t^2+
      (b^3+f^3+6*(a*b*c+m*f*g)-K*σ^3-H)*t^3+
      (3*(a^2*c+m^2*g+a*b^2+m*f^2)-3*K*σ^2)*t^4+
      (3*(a^2*b+m^2*f)-3*K*σ)*t^5+
      (a^3+m^3-K)*t^6=0 := by linear_combination r t
  obtain ⟨j,k,l,_,_,_,q⟩ := weights h
  exact ⟨(sub_eq_zero.mp j).symm,sub_eq_zero.mp k,sub_eq_zero.mp l,(sub_eq_zero.mp q).symm⟩

theorem degree_one {Y : ℚ[X]} (d : Y.natDegree≤1) (t : ℚ) :
    Y.eval t=Y.coeff 1*t+Y.coeff 0 := by
  rw [decomposition (by omega),coeff_eq_zero_of_natDegree_lt (show Y.natDegree<3 by omega),
    coeff_eq_zero_of_natDegree_lt (show Y.natDegree<2 by omega)]
  ring

theorem degree_two {Y : ℚ[X]} (d : Y.natDegree≤2) (t : ℚ) :
    Y.eval t=Y.coeff 2*t^2+Y.coeff 1*t+Y.coeff 0 := by
  rw [decomposition (by omega),coeff_eq_zero_of_natDegree_lt (show Y.natDegree<3 by omega)]
  ring

#print axioms match_low

end ThreeCubesResearch.QuadraticContact
