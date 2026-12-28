import Dec26GUSigned
import FormalConjectures.Wikipedia.SumOfThreeCubes

/-! Two integer equalities from the mixed norm construction.
The output equations are polynomial, with a freely varying level. -/

namespace ThreeCubesResearch.GUNorm

open SumOfThreeCubes

structure Input (a b u S d : ℤ) : Prop where
  square : u^2=9*a^4-12*(a^3-b^3)*S
  mixed : d*u=3*a^2*S-2*a^3-4*b^3

theorem of_divisions {a b u S d : ℤ} (ne : a^3≠b^3)
    (h : 12*(a^3-b^3)*S=9*a^4-u^2)
    (e : 4*(a^3-b^3)*u*d=(a^3-4*b^3)^2-a^2*u^2) : Input a b u S d := by
  refine ⟨by linear_combination h,?_⟩
  apply mul_left_cancel₀ (mul_ne_zero (by decide : (4:ℤ)≠0) (sub_ne_zero.mpr ne))
  linear_combination e-a^2*h

theorem product {a b u S d : ℤ} (p : Input a b u S d) :
    u*(u+3*S*d)=9*a^2*(a-S)^2 := by
  linear_combination p.square+3*S*p.mixed

theorem scaled {a b u S d : ℤ} (p : Input a b u S d) :
    u^2*(S^3+3*S*d^2-4*b^3)=(a-S)^3*(9*a*(a^3-4*b^3)-u^2) := by
  linear_combination (S^3-4*b^3+(a-S)^3)*p.square+
    3*S*(d*u+3*a^2*S-2*a^3-4*b^3)*p.mixed

theorem level {a b u S d n : ℤ} (p : Input a b u S d) (nu : u≠0)
    (eq : 4*n*u^2=(a-S)^3*(9*a*(a^3-4*b^3)-u^2)) :
    S^3+3*S*d^2-4*b^3=4*n := by
  apply mul_left_cancel₀ (pow_ne_zero 2 nu)
  linear_combination scaled p - eq

theorem represented {a b u S d n : ℤ} (p : Input a b u S d) (nu : u≠0)
    (eq : 4*n*u^2=(a-S)^3*(9*a*(a^3-4*b^3)-u^2)) (par : 2∣S+d) :
    ∃ x z : ℤ, x+z=S ∧ x-z=d ∧ x^3+(-b)^3+z^3=n := by
  obtain ⟨x,hx⟩ := par
  refine ⟨x,S-x,by ring,by omega,?_⟩
  have e := level p nu eq
  rw [show d=2*x-S by omega] at e
  apply mul_left_cancel₀ (by decide : (4:ℤ)≠0)
  linear_combination e

theorem original {a b u S d n : ℤ} (p : Input a b u S d) (nu : u≠0)
    (eq : 4*n*u^2=(a-S)^3*(9*a*(a^3-4*b^3)-u^2)) (par : 2∣S+d) :
    IsSumOfThreeCubes n := by
  obtain ⟨x,z,_,_,e⟩ := represented p nu eq par
  exact ⟨x,-b,z,e.symm⟩

theorem reflected {a b u S d n : ℤ} (p : Input a b u S d) (nu : u≠0)
    (eq : 4*(n-2*b^3)*u^2=(a-S)^3*(9*a*(a^3-4*b^3)-u^2)) (par : 2∣S+d) :
    IsSumOfThreeCubes n := by
  obtain ⟨x,z,_,_,e⟩ := represented p nu eq par
  exact ⟨x,b,z,by linear_combination -e⟩

theorem example_146 : Input (-27) (-108) 18225 (-22) 276 ∧
    (127:ℤ)^3+108^3+(-149)^3=146 ∧
    (4:ℤ)*146*18225^2=((-27)-(-22))^3*(9*(-27)*((-27)^3-4*(-108)^3)-18225^2) :=
  ⟨⟨by decide, by decide⟩,by decide,by decide⟩

#print axioms represented
#print axioms reflected
#print axioms example_146
end ThreeCubesResearch.GUNorm
