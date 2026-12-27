import Dec26RSBalanced

/-! Polynomial and local algebra for exact limiting direction (1,0).
The use of the Hasse norm theorem, Meyer's theorem, interpolation and
restriction to integral progressions is on paper. -/
namespace ThreeCubesResearch.RaySufficiency.Axis

variable {R : Type*} [CommRing R]

theorem discriminant {a c v J θ : R} (hv : v^2=a+c*θ^2) (hj : J^2= -3) :
    (J*v)^2+12*c*θ^2= -3*(a-3*c*θ^2) := by
  linear_combination v^2*hj-3*hv

theorem transferRoot {v c θ J t T b : R}
    (ht : b*(6*c*t+J*v)=T)
    (hd : T^2=((J*v)^2+12*c*θ^2)*b^2) :
    12*c*b^2*(3*c*t^2+J*v*t-θ^2)=0 := by
  linear_combination (b*(6*c*t+J*v)+T)*ht+hd

theorem linkedTransfer {a b l k C D : R}
    (hc : a*D=b*C) (hl : b*k=a*l) :
    a*b*(k*D-l*C)=0 := by
  linear_combination b*k*hc+b*C*hl

def revNorm (d e f z : R) := (1-d*z)*(1-e*z)*(1-f*z)

def first (d e f a b c : R) := (1-a)*d+(1-b)*e+(1-c)*f
def second (d e f a b c : R) :=
  (d+e+f)*first d e f a b c+(a*b-1)*d*e+(a*c-1)*d*f+(b*c-1)*e*f

theorem quotient (d e f a b c z : R) :
    revNorm (a*d) (b*e) (c*f) z -
      revNorm d e f z*(1+first d e f a b c*z+second d e f a b c*z^2) =
      z^3*(d*e*f*(1-a*b*c+first d e f a b c*z+second d e f a b c*z^2)
         +(d+e+f)*second d e f a b c
         -(d*e+d*f+e*f)*(first d e f a b c+second d e f a b c*z)) := by
  unfold revNorm
  generalize hk : second d e f a b c=k
  have he : k=(d+e+f)*first d e f a b c+(a*b-1)*d*e+
      (a*c-1)*d*f+(b*c-1)*e*f := hk.symm
  generalize hm : first d e f a b c=m at he ⊢
  have hr : m=(1-a)*d+(1-b)*e+(1-c)*f := hm.symm
  linear_combination -z^2*he-z*hr

def N (x y : R) := x^2-x*y+y^2

theorem inverseNorm (u v h z : R) :
    N (1+u*z^2) (h*z+v*z^2)*(1+h*z-(2*u-v)*z^2) =
      1+z^3*((1+h*z-(2*u-v)*z^2)*(h*(2*v-u)+N u v*z)
           +h*(4*u-2*v+h^2)-(2*u-v)*(2*u-v+h^2)*z) := by
  unfold N
  ring

theorem traceDefect (u v h z : R) :
    1+u*z^2+(h*z+v*z^2)-(1+h*z-(2*u-v)*z^2) = 3*u*z^2 := by
  ring

theorem twoObstruction (t : ℤ) : (3*t^2+1)%8 ≠ 0 := by
  have hr : (3*t^2+1)%8=(3*(t%8)^2+1)%8 := by
    simp only [Int.add_emod, Int.mul_emod, sq, Int.emod_emod]
  rw [hr]
  have hu := Int.emod_lt_of_pos t (by decide : (0:ℤ)<8)
  have hl := Int.emod_nonneg t (by decide : (8:ℤ)≠0)
  interval_cases t%8 <;> decide

theorem twoValuation (a r : ℤ) (ha : a%8=1) : (a+3*r^2)%8≠0 := by
  have h : (a+3*r^2)%8=(3*r^2+1)%8 := by
    rw [Int.add_emod, ha, add_comm, Int.add_emod (3*r^2) 1 8, show (1:ℤ)%8=1 by decide]
  rw [h]
  exact twoObstruction r

#print axioms discriminant
#print axioms transferRoot
#print axioms linkedTransfer
#print axioms quotient
#print axioms inverseNorm
#print axioms traceDefect
#print axioms twoObstruction
#print axioms twoValuation

end ThreeCubesResearch.RaySufficiency.Axis
