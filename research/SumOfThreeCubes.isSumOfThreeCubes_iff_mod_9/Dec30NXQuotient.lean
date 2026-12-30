import Dec30NXSplit

/-! A level equation from the first and third cross product coordinates, and a linear formula for its auxiliary parameter. -/

namespace ThreeCubesResearch.NX
open NormGrid EisensteinResidual FX.Unitary QuadraticAlgebra

set_option maxHeartbeats 2000000

section
variable {R : Type*} [CommRing R]

theorem Edge.level {w t A B C a b c x y z p : R}
    (s : w+t+1=0) (r : w*t=1)
    (h : Edge w t A B C a b c x y z p) :
    (x^3+(y+z)*(y+w*z)*(y+t*z))*B^3-((y+w*z)*A+w*x*B)^3 =
    (((y+t*z)*a+t*x*b)*B-((y+w*z)*A+w*x*B)*b)*p*(y+w*z) := by
  linear_combination
    (y+w*z)*(y+t*z)*B*h.f+(y+w*z)*((t-w)*x*B-(y+w*z)*A)*h.h-
    x^3*B^3*(omega_cube s r)-(y+w*z)^2*x*A^2*B*s-
    (y+w*z)*x^2*A*B^2*(2*(omega_sq s r)+r+s)

end

def aux (v : Vec Eis) (x y z : ℤ) : Eis :=
  (y+W*z)*v.r+W*x*v.s

def cubeSum (x y z : ℤ) : ℤ := x^3+y^3+z^3

theorem level_eq {v : Vec Eis} {x y z : ℤ} {p : Eis}
    (h : Edge W (star W) v.r v.s v.t (star v.r) (star v.s) (star v.t) x y z p) :
    (cubeSum x y z : Eis)*v.s^3-(aux v x y z)^3 =
    (star (aux v x y z)*v.s-aux v x y z*star v.s)*p*(y+W*z) := by
  have u : (cubeSum x y z : Eis)=
      (x:Eis)^3+(y+z:Eis)*(y+W*z)*(y+star W*z) := by
    unfold cubeSum
    push_cast
    linear_combination -(y+z:Eis)*y*z*Wtrace-(y+z:Eis)*(z:Eis)^2*Wnorm
  rw [u]
  simp only [aux,star_add,star_mul,star_intCast]
  linear_combination h.level Wtrace Wnorm

theorem aux_mul (v : Vec Eis) (x y z : ℤ) :
    aux v x y z*star v.s=
      -star W*((pairProd v).re*y-(pairProd v).im*z : ℤ)+
      W*(v.s.norm*x+((pairProd v).im-(pairProd v).re)*y+(pairProd v).re*z : ℤ) := by
  have r : (pairProd v).re+W*(pairProd v).im = pairProd v := by
    apply QuadraticAlgebra.ext <;> simp [W]
  simp only [aux,Int.cast_sub,Int.cast_mul,Int.cast_add,norm_eis]
  unfold pairProd at *
  linear_combination
    -(y+W*z)*r+
    (v.r*star v.s).re*(y:Eis)*Wtrace+
    (v.r*star v.s).im*(z:Eis)*(omega_sq Wtrace Wnorm)

theorem aux_value {v : Vec Eis} (h : zeroLine v) (p : Eis) :
    let T := triples v p
    aux v T.r T.s T.t*star v.s=
      star W*(gamma v*leftTest v p : ℤ)+W*(3*kappa v*rightTest v p : ℤ) := by
  simp only [aux_mul,split_left h,split_right h,neg_mul,Int.cast_neg]
  ring

#print axioms Edge.level
#print axioms level_eq
#print axioms aux_mul
#print axioms aux_value

end ThreeCubesResearch.NX
