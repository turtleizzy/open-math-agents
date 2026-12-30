import Dec29FXUnitaryOrientation

/-! Rational variation of a split seed and the degree-six balanced
identities for Dec29FXUnitaryApprox.md. -/

namespace ThreeCubesResearch.FX.Unitary.Seed

variable {R : Type*} [CommRing R]

theorem seed {l b H K u v Z : R}
    (e : 4*(l^2*K^3-b*H^3)*H*Z =
        (l^2*K^4+8*b*K*H^3)*v^2+3*u^2) :
    4*(l^2*K^3-b*H^3)*H^3*(l^2*Z^3-b*v^6)=
      (v*(2*(l^2*K^3-b*H^3)*v^2+3*l^2*K^2*(H*Z-K*v^2)))^2+
      3*(l*u*(H*Z-K*v^2))^2 := by
  linear_combination l^2*(H*Z-K*v^2)^2*e

theorem scale (K L θ : R) :
    (-K^2+2*K*L*θ+2*L^2*θ^2)^2 =
    (K^4+8*θ^3*K*L^3)-4*L*(K^3-θ^3*L^3)*θ := by ring

theorem basic (C u r : R) :
    (3*C^2*r^2+(C+u)^2*(C-u))*
      ((C^2-C*u+u^2+3*C*r^2)^2+3*r^2*(C+u)^2*(C-u))=
    (C^3+u^3)^2*(C-u)+3*r^2*(2*C^3-u^3+3*C^2*r^2)^2 := by ring

theorem block (C u t : R) :
    let r := (C^3+u^3)*t
    (C+u)*(C^2-C*u+u^2+3*C*r^2)=(C^3+u^3)*(1+3*C*r*t*(C+u)) := by
  simp only
  ring

theorem total {C u t D x : R} (s : C^3+u^3≠0) [IsDomain R]
    (e : D*x=C+3*t^2*(2*C^3-u^3+3*C^2*((C^3+u^3)*t)^2)^2) :
    let r := (C^3+u^3)*t
    (3*C^2*r^2+(C+u)^2*(C-u))*
      ((1+3*C*r*t*(C+u))^2+3*t^2*(C+u)^4*(C-u))=
    (C+u)^2*(D*x-u) := by
  let r := (C^3+u^3)*t
  let P := C^2-C*u+u^2+3*C*r^2
  let B := 2*C^3-u^3+3*C^2*r^2
  let A := C^3+u^3
  let G := 3*C^2*r^2+(C+u)^2*(C-u)
  let Q := 1+3*C*r*t*(C+u)
  have a : (C+u)*P=A*Q := block C u t
  have f : G*(P^2+3*r^2*(C+u)^2*(C-u))=A^2*(C-u)+3*r^2*B^2 := basic C u r
  have u₁ : G*(P^2+3*r^2*(C+u)^2*(C-u))=A^2*(D*x-u) := by
    rw [f,e]
    change A^2*(C-u)+3*(A*t)^2*B^2=A^2*(C+3*t^2*B^2-u)
    ring
  change G*(Q^2+3*t^2*(C+u)^4*(C-u))=(C+u)^2*(D*x-u)
  apply mul_left_cancel₀ (pow_ne_zero 2 (show A≠0 from s))
  change G*(P^2+3*(A*t)^2*(C+u)^2*(C-u))=A^2*(D*x-u) at u₁
  linear_combination (C+u)^2*u₁ - G*((C+u)*P+A*Q)*a

theorem norm_pair {C u t r J U : R} (j : J^2= -3) (s : U^2=C-u) :
    (1+t*(C+u)*(3*C*r+J*(C+u)*U))*
      (1+t*(C+u)*(3*C*r-J*(C+u)*U))=
    (1+3*C*r*t*(C+u))^2+3*t^2*(C+u)^4*(C-u) := by
  linear_combination -t^2*(C+u)^4*U^2*j+3*t^2*(C+u)^4*s

#print axioms seed
#print axioms scale
#print axioms basic
#print axioms total
#print axioms norm_pair

end ThreeCubesResearch.FX.Unitary.Seed
