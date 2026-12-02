import Mathlib.Tactic

/-! Polynomial certificates for the asymmetric trace of the linear identity
over Q(∛2). The group-law derivation and arithmetic classification are in
`linear_cubic_field_trace.md`. -/
namespace ThreeCubesResearch.LinearCubicFieldTrace

def D (r s : ℤ) := s^6 + 5*s^3*r^3 + 13*r^6
def U (r s : ℤ) := s^9-6*s^6*r^3-69*s^3*r^6-89*r^9
def V (r s : ℤ) := s^9+21*s^6*r^3+66*s^3*r^6+19*r^9

theorem trace_identity (r s : ℤ) :
    (18*r^2*s*D r s)^3+(2*U r s)^3+(-2*V r s)^3 =
      -24*(2*r^3-s^3)^2*(3*r*D r s)^3 := by
  dsimp [D,U,V]
  ring

theorem remainders (r s : ℤ) :
    U r s=(s^3-11*r^3)*D r s-27*r^6*(s^3-2*r^3) ∧
    V r s=(s^3+16*r^3)*D r s-27*r^6*(s^3+7*r^3) ∧
    D r s=(s^3+7*r^3)*(s^3-2*r^3)+27*r^6 := by
  dsimp [D,U,V]
  constructor
  · ring
  constructor <;> ring

theorem size (r s : ℤ) : 4*D r s=(2*s^3+5*r^3)^2+27*r^6 := by
  dsimp [D]
  ring

theorem three_valuation : ∀ r s : ZMod 27, r.val%3≠0 ∨ s.val%3≠0 →
    (s^6+5*s^3*r^3+13*r^6 : ZMod 27).val%3=0 →
    (s^6+5*s^3*r^3+13*r^6 : ZMod 27)=9 ∨
      (s^6+5*s^3*r^3+13*r^6 : ZMod 27)=18 := by decide +kernel

#print axioms trace_identity
#print axioms remainders
#print axioms size
#print axioms three_valuation
end ThreeCubesResearch.LinearCubicFieldTrace
