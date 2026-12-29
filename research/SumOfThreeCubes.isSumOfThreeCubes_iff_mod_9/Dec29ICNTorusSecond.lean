import Dec29ICNTorusUniversal

/-! The second quotient gives a second independent explicit norm from ∛3. -/
namespace ThreeCubesResearch.ICN.Torus.Lift
variable {R : Type*} [CommRing R]

theorem fixed_lift {l u : R} (h : l*(l-1+6*u)=u^3) :
    nm (l+2*u) 0 (-u) 3=l*nm (u+4) 3 2 3 ∧
    nm (u+4) 3 2 3=1-6*u+12*u^2+u^3 := by
  unfold nm
  constructor
  · linear_combination (l+1)*h
  · ring

theorem second_boundary {u v : R} (h : 3*v^2= -d u) :
    3*(v*j u)^2+(27*u^3)^2+4*(q u)^3=0 := by
  linear_combination (j u)^2*h+second_quotient u

theorem cyclic_declination {R : Type*} [Field R] [CharZero R] (u : R)
    (h : q u= -(9*u^2)) : (-u)^3-12*(-u)^2-6*(-u)-1=0 := by
  unfold q at h
  linear_combination -h

theorem cyclic_kernel {a b u : R} (h : a^3=3)
    (ha : b=4+3*a+2*a^2) (hb : u= -(b)) : q u= -(9*u^2) := by
  rw [hb,ha]
  unfold q
  linear_combination -(radical h)

#print axioms fixed_lift
#print axioms second_boundary
#print axioms cyclic_declination
#print axioms cyclic_kernel
end ThreeCubesResearch.ICN.Torus.Lift
