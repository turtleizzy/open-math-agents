import Dec27IDSame
import Dec27IDSameDistinct

/-! Construction of three distinct affine points from a squarefree value
of the two-variable cubic, including the prescribed common denominator. -/
namespace ThreeCubesResearch.ID.Same
open HardQuadraticSecant (Mark On Aligned)

variable {a b c u n : ℤ}

theorem construct (ha : Odd a) (ha3 : ¬(3:ℤ)∣a) (hb3 : ¬(3:ℤ)∣b)
    (hab : IsCoprime a b) (hl : ¬IsUnit b) (hn : Squarefree n)
    (he : 4*n=u^3*b^6-9*u*a^2*c^2+4*c^3)
    (hm : 12*b∣c-(2*a^2+3*b^2)*u) :
    (3∣n ∧ ¬9∣n) ∧ ∃ x y z : ℤ, x^3+y^3+z^3=n ∧ x+y=u*b^2 ∧
      b*(x-y)=3*a*c-6*u*a^3 ∧ z=c-3*u*a^2 ∧ Root (x+y) (x-y) z a b ∧
      ∃ P Q : Mark ℤ, P.den≠0 ∧ Q.den≠0 ∧ On n P ∧ On n Q ∧ On n (last x y z) ∧
        Aligned P Q (last x y z) ∧ common P Q b ∧ ¬clears P 1 ∧ ¬clears Q 1 ∧
        P.z*Q.den≠Q.z*P.den := by
  obtain ⟨v,hv⟩ := hm
  obtain ⟨w,c',n',x,y,z,h⟩ := supply b u v ha
  have hc : c'=c := by linear_combination h.hc-hv
  subst c'
  have hn' : n'=n := by
    apply mul_left_cancel₀ (by decide : (4:ℤ)≠0)
    linear_combination h.level-he
  subst n'
  refine ⟨h.hard hb3 ha3 hn,x,y,z,h.sol,h.add,h.rel,h.hz,?_,h.distinct hb3 ha3 hab hn hl⟩
  unfold Root
  linear_combination 3*a^3*h.add+3*a*b^2*h.hz-b^2*h.rel

#print axioms construct

end ThreeCubesResearch.ID.Same
