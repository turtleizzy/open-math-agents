import TwoPoleCubicTwists

/-! An elementary infinitesimal rigidity identity for parametrized cubics
with fixed rational flexes at the two poles. -/
namespace ThreeCubesResearch.TwoPolePolynomialRigidity
open Polynomial
variable {K : Type*} [Field K]

theorem minors {P Q R I J L U V W : K[X]}
    (on : P^3+Q^3+R^3=X^3) (cop : IsCoprime P X)
    (left : P^2*I+Q^2*J+R^2*L=0)
    (right : P^2*U+Q^2*V+R^2*W=0)
    (bound : (J*W-L*V).natDegree < (P^2).natDegree) :
    J*W=L*V ∧ L*U=I*W ∧ I*V=J*U := by
  have one : Q^2*(J*W-L*V)=P^2*(L*U-I*W) := by
    linear_combination W*left-L*right
  have two : R^2*(J*W-L*V)=P^2*(I*V-J*U) := by
    linear_combination J*right-V*left
  have dvd : P^2∣X^3*(J*W-L*V) := by
    refine ⟨P*(J*W-L*V)+Q*(L*U-I*W)+R*(I*V-J*U),?_⟩
    rw [←on]
    linear_combination Q*one+R*two
  have div : P^2∣J*W-L*V := cop.pow_left.pow_right.dvd_of_dvd_mul_left dvd
  have zero : J*W-L*V=0 := by
    by_contra hn
    exact (not_le_of_gt bound) (natDegree_le_of_dvd div hn)
  have nz : P^2≠0 := by
    intro h
    rw [h,natDegree_zero] at bound
    omega
  rw [zero, mul_zero] at one two
  exact ⟨sub_eq_zero.mp zero, sub_eq_zero.mp ((mul_eq_zero.mp one.symm).resolve_left nz),
    sub_eq_zero.mp ((mul_eq_zero.mp two.symm).resolve_left nz)⟩

theorem flex_bound (P J L V W : K[X]) (d : ℕ) (deg : P.natDegree=d)
    (Jd : J.natDegree≤d) (Ld : L.natDegree<d) (Vd : V.natDegree≤d) (Wd : W.natDegree<d) :
    (J*W-L*V).natDegree < (P^2).natDegree := by
  rw [natDegree_pow,deg]
  apply lt_of_le_of_lt (natDegree_sub_le _ _)
  have b₁ := natDegree_mul_le (p:=J) (q:=W)
  have b₂ := natDegree_mul_le (p:=L) (q:=V)
  omega

theorem tangent (P Q R : K[X]) (on : P^3+Q^3+R^3=X^3) [CharZero K] :
    P^2*(X*derivative P-P)+Q^2*(X*derivative Q-Q)+R^2*(X*derivative R-R)=0 := by
  have d := congrArg derivative on
  norm_num [derivative_add,derivative_pow,derivative_X] at d
  have c3 : C (3:K)=(3:K[X]) := map_ofNat C 3
  rw [c3] at d
  have h : (3:K[X])*
      (P^2*(X*derivative P-P)+Q^2*(X*derivative Q-Q)+R^2*(X*derivative R-R))=0 := by
    linear_combination X*d-3*on
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast (by norm_num : (3:K)≠0))

#print axioms minors
#print axioms flex_bound
#print axioms tangent
end ThreeCubesResearch.TwoPolePolynomialRigidity
