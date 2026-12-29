import Dec29OrbitReduce

/-! The two factors and the exceptional binary cubic equality. -/
namespace ThreeCubesResearch.FOrbit

open EisensteinResidual QuadraticAlgebra
namespace Line

variable {a b c : Eis} {m L : ℤ}

def denom (a c : Eis) := a.norm^2+c.norm*H a c

theorem determinant (a c : Eis) :
    P a*denom a c-3*d a c*g a c*h a c =
      a.norm^2*(P a-P c) := by
  simp [denom,H,P,d,g,h,step,norm_formula,pow_succ]
  ring

variable {s D n : ℤ}

theorem Reduced.divisor (v : Reduced n m a c s D) :
    (denom a c-3*m*g a c)*(P a-m*s*g a c) =
      a.norm^2*(P a-P c) := by
  rw [←determinant,v.factor]
  unfold denom
  linear_combination -m*g a c*v.plane

theorem Reduced.divisor_step (v : Reduced n m a c s D) :
    (denom a c*D-3*d a c*g a c)*(denom a c*(m*s)-3*d a c*h a c) =
      -3*d a c*(a.norm^2*(P a-P c)) := by
  rw [←determinant,v.factor]
  unfold denom
  linear_combination D*m*(a.norm^2+c.norm*H a c)*v.plane

theorem Reduced.free (v : Reduced n m a c s D)
    (j : denom a c=3*m*g a c) : P a=P c ∧ D*h a c=P a := by
  have t := v.divisor
  rw [j,sub_self,zero_mul] at t
  have h := v.plane
  change s*(denom a c-3*m*g a c)=_ at h
  rw [j,sub_self,mul_zero] at h
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp t.symm).resolve_left
    (pow_ne_zero 2 v.pos.ne')), by omega⟩

theorem Reduced.split (v : Reduced n m a c s D) (e : P a=P c) :
    denom a c=3*m*g a c ∨ m*s*g a c=P a := by
  have t := v.divisor
  rw [←e,sub_self,mul_zero] at t
  exact (mul_eq_zero.mp t).imp sub_eq_zero.mp (fun k => (sub_eq_zero.mp k).symm)

#print axioms determinant
#print axioms Reduced.divisor
#print axioms Reduced.divisor_step
#print axioms Reduced.free
#print axioms Reduced.split

end Line

end ThreeCubesResearch.FOrbit
