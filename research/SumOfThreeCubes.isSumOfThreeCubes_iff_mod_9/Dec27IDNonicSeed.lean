import Dec27IDNonic

/-! A specialization with an irreducible cubic quotient and no lift over ℚ₁₁. -/
namespace ThreeCubesResearch.IDTraceNorm

def H₀ {R : Type*} [CommRing R] (p r : R) := 243*p^3+243*p^2*r+17*p*r^2+9*r^3

theorem seed (x y : ℤ) :
    G 1 3 x y = 81*H₀ (P x y) (Z x y) := by
  have e := quotient 1 3 x y
  unfold H W m C D at e
  unfold H₀
  apply mul_left_cancel₀ (by decide : (8:ℤ) ≠ 0)
  linear_combination e

theorem irreducible_test : ∀ r : ZMod 5, H₀ 1 r≠0 := by
  decide

theorem simple :
    H₀ 1 (2:ZMod 11)=0 ∧ (243+34*2+27*2^2 : ZMod 11)≠0 := by decide

theorem lift_test : ∀ x : ZMod 11,
    H₀ (x*(x+1)) ((x-1)*(2*x+1)*(x+2)) ≠ 0 := by
  decide

theorem auxiliary (d x y : ℤ) :
    G (1+d) 0 x y=d^3*3*R ((3+3*d+d^2)*P x y)
      (2*(2+d)*q x y*x) (2*(2+d)*q x y*y) := by
  have e : t₀ (1+d) 0 x y=d*((3+3*d+d^2)*P x y) := by
    unfold t₀ A B P
    ring
  have g : k₀ (1+d) 0 x y=d*(2*(2+d)*q x y) := by
    unfold k₀ m
    ring
  unfold G
  rw [e,g,mul_assoc d,mul_assoc d]
  unfold R q P
  ring

theorem auxiliary_limit (x y : ℤ) :
    3*R (3*P x y) (4*q x y*x) (4*q x y*y) =
    3*P x y*(27*(P x y)^2+32*(q x y)^3) := by
  unfold R q P
  ring

#print axioms seed
#print axioms irreducible_test
#print axioms simple
#print axioms lift_test
#print axioms auxiliary
#print axioms auxiliary_limit
end ThreeCubesResearch.IDTraceNorm
