import Dec30QCSolidCancel

/-! Scalar equations before any division by the norm of the last entry. -/
namespace ThreeCubesResearch.QC

namespace Flag.Solid
open EisensteinResidual QuadraticAlgebra FX.Unitary

variable (k : Key) {n L e : ℤ}

def Xnum (k : Key) (L e : ℤ) := k.T*(L+k.A*e)

theorem sum_pair (h : k.P*e=k.U+k.V-3*k.S*L) :
    k.Y L e+k.Z L e=k.T^2*e := by linear_combination k.balance L e-h

theorem scalar (h : 3*k.B*L= -k.H) (e : ℤ) :
    (2*k.R-k.S)*k.Y L e+(2*k.S-k.R)*k.Z L e-3*k.A*Xnum k L e+
      k.T*e*(k.A^2-k.A*k.B+k.B^2)=0 := by
  unfold Key.Y Key.Z Xnum Key.A
  linear_combination k.bilinear.1+((k.B-2*(-k.M-k.B))*e-3*L)*k.norm_RS+k.T*h

theorem cubic (h : 3*k.B*L= -k.H)
    (hp : k.P*e=k.U+k.V-3*k.S*L) (hn : k.T^3*n=k.level L e) :
    Xnum k L e^3+k.Y L e^3+k.Z L e^3=(k.T^2)^3*n := by
  have f := k.pair_square L e
  have g : k.Y L e^3+k.Z L e^3=k.T^2*e*(k.Y L e^2-k.Y L e*k.Z L e+k.Z L e^2) := by
    linear_combination (k.Y L e^2-k.Y L e*k.Z L e+k.Z L e^2)*sum_pair k hp
  rw [add_assoc,g,f]
  unfold Xnum Key.J Key.A
  unfold Key.level at hn
  linear_combination -k.T^3*hn+k.T^3*e*(k.B*e-L+k.M*e)*h

#print axioms sum_pair
#print axioms scalar
#print axioms cubic

end Flag.Solid

end ThreeCubesResearch.QC
