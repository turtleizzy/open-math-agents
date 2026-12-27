import Dec26GUFlexCross
import Dec26FlexTransfer

/-! A transfer from an integral split point using the gcd of one
difference. The factor t may absorb arbitrary primes of the pair sum. -/

namespace ThreeCubesResearch.GUFlex

variable {b u t X Y C V L G n : ℤ}

structure Rotate (b u t X Y C V L G : ℤ) : Prop where
  gap : X^2+X*Y+Y^2=b^2*u*L
  first : (X-Y)*(t*L)+3*C*Y=b*u*V
  second : (X+Y)*(t*L)-C*(2*X+Y)=b*u*G

theorem rotate (nb : b≠0) (nu : u≠0)
    (cp : IsCoprime (t*(X-Y)) (b*u))
    (cubic : t*(X^3-Y^3)+3*u*C*Y*b^2=u^2*V*b^3) :
    ∃ L G : ℤ, Rotate b u t X Y C V L G := by
  have c : IsCoprime (b^2*u) (t*(X-Y)) :=
    (cp.symm.of_mul_left_left.pow_left).mul_left cp.symm.of_mul_left_right
  have gap : b^2*u∣X^2+X*Y+Y^2 := by
    apply c.dvd_of_dvd_mul_right
    exact ⟨b*u*V-3*C*Y,by linear_combination cubic⟩
  obtain ⟨L,hl⟩ := gap
  have h : (X-Y)*(t*L)+3*C*Y=b*u*V := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 nb) nu)
    linear_combination cubic-t*(X-Y)*hl
  have g : b*u∣(X+Y)*(t*L)-C*(2*X+Y) := by
    apply cp.of_mul_left_right.symm.dvd_of_dvd_mul_right
    exact ⟨(X+Y)*V-2*b*C*L,by linear_combination (X+Y)*h-2*C*hl⟩
  obtain ⟨G,hg⟩ := g
  exact ⟨L,G,hl,h,hg⟩

theorem Rotate.inverse (r : Rotate b u t X Y C V L G) (nb : b≠0) (nu : u≠0) :
    (X-Y)*G=(X+Y)*V-2*b*C*L := by
  apply mul_left_cancel₀ (mul_ne_zero nb nu)
  linear_combination (X+Y)*r.first-(X-Y)*r.second-2*C*r.gap

theorem Rotate.parity (r : Rotate b u t X Y C V L G) (nb : b≠0) (nu : u≠0)
    (cp : IsCoprime (X-Y) (b*u)) :
    2∣G-V := by
  obtain ⟨a,c,hc⟩ := cp
  exact ⟨a*(Y*V-b*C*L)+c*(Y*(t*L)-C*(X+2*Y)),by
    linear_combination a*r.inverse nb nu+c*(r.first-r.second)-(G-V)*hc⟩

theorem Rotate.equation (r : Rotate b u t X Y C V L G) (nb : b≠0) (nu : u≠0) :
    u*(V^2+3*G^2)=4*L*((t*L)^2-3*C*t*L+3*C^2) := by
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 nb) nu)
  linear_combination -((X-Y)*(t*L)+3*C*Y+b*u*V)*r.first -
    3*((X+Y)*(t*L)-C*(2*X+Y)+b*u*G)*r.second +
    4*((t*L)^2-3*C*t*L+3*C^2)*r.gap

theorem integral_split (nb : b≠0) (nu : u≠0)
    (cp : IsCoprime (t*(X-Y)) (b*u))
    (cubic : t*(X^3-Y^3)+3*u*C*Y*b^2=u^2*V*b^3)
    (par : 2∣V-t*u) (level : 4*n=4*C^3+t*u*((t*u)^2-V^2)) :
    SumOfThreeCubes.IsSumOfThreeCubes n := by
  obtain ⟨L,G,r⟩ := rotate nb nu cp cubic
  have p := r.parity nb nu cp.of_mul_left_right
  have hz : 2∣t*u-G := by omega
  obtain ⟨z,hz⟩ := hz
  refine ⟨C-t*L,t*u-z,z,?_⟩
  apply mul_left_cancel₀ (show (4:ℤ)≠0 by decide)
  linear_combination level-t*r.equation nb nu-3*t*u*(t*u-2*z+G)*hz

#print axioms rotate
#print axioms Rotate.equation
#print axioms integral_split

end ThreeCubesResearch.GUFlex
