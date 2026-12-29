import Dec29ICNSquareLow

/-! Determinant identities giving the leading balance equation, and
the differential system when a pair sum is constant. -/
namespace ThreeCubesResearch.ICN.Binary
open Polynomial

section
variable {R : Type*} [CommRing R]

theorem jacobian {x y z f n a b c g A B D G : R}
    (e : x^3+y^3+z^3=n*f^2)
    (u : 3*x^2*a+3*y^2*b+3*z^2*c=2*n*f*g)
    (v : 3*x^2*A+3*y^2*B+3*z^2*D=2*n*f*G) :
    3*y^2*(x*(b*D-c*B)-y*(a*D-c*A)+z*(a*B-b*A)) =
      n*f*(-3*f*(a*D-c*A)+2*x*(g*D-c*G)+2*z*(a*G-g*A)) := by
  linear_combination -3*(a*D-c*A)*e+(x*D-z*A)*u+(z*a-x*c)*v

theorem leading (d t x z p a c g : R) :
    -3*p*(a*((d-1)*z-t*c)-c*(d*x-t*a)) +
    2*x*(g*((d-1)*z-t*c)-c*(3*p-t*g)) +
    2*z*(a*(3*p-t*g)-g*(d*x-t*a)) =
    3*p*((d-2)*x*c-(d-3)*a*z)-2*g*x*z := by ring

theorem constant_pair (x y z a c A D : R) :
    2*(x*((-a)*D-c*(-A))-y*(a*D-c*A)+z*(a*(-A)-(-a)*A)) =
    -(x+y)*(2*a*D-2*c*A) := by ring

end

theorem no_high_degree {p A B : Poly} {k : ℕ} {c : ℚ}
    (hp : Prime p) (dp : p.natDegree=3) (an : A≠0) (bn : B≠0)
    (da : A.natDegree=k+3) (db : B.natDegree≤k+2)
    (dv : A^2 ∣ B^3)
    (eq :
      -3*p*(derivative A*((k+2:Poly)*B-X*derivative B)-derivative B*((k+3:Poly)*A-X*derivative A)) +
      2*A*(derivative p*((k+2:Poly)*B-X*derivative B)-derivative B*(3*p-X*derivative p)) +
      2*B*(derivative A*(3*p-X*derivative p)-derivative p*((k+3:Poly)*A-X*derivative A))
        = C c*A^2) : False := by
  apply no_balance (c:=c) hp dp an bn da db dv
  unfold Balance
  rw [Nat.cast_add,Nat.cast_one]
  linear_combination eq

theorem no_constant_pair_critical {W z h f k c n : ℚ} (hn : h≠0)
    (kn : k≠0) (cn : c≠0) (e : h^3+3*h*W^2+4*z^3=4*n*f^2)
    (h₁ : k*f=0) (h₂ : c*W=0) : False := by
  have fn := (mul_eq_zero.mp h₁).resolve_left kn
  have wn := (mul_eq_zero.mp h₂).resolve_left cn
  apply no_critical (z:=z) hn
  rw [fn,wn] at e
  linear_combination e

#print axioms jacobian
#print axioms leading
#print axioms constant_pair
#print axioms no_high_degree
#print axioms no_constant_pair_critical
end ThreeCubesResearch.ICN.Binary
