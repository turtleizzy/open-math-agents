import Dec26GUSquareConverse

/-! Split a cubic norm against an adjugate. The determinant need not be a unit. -/
namespace ThreeCubesResearch.GUOpp

section
variable {R : Type*} [CommRing R]

theorem norm_identity (a b d x y : R) :
    2*((a*y^2+d*b*x^2)^3-(a^3+d*b^3)*(y^3-d*x^3)^2)=
      d*(a*x+b*y)^2*((d*x^3+y^3)*(a*x+b*y)+3*(a*x-b*y)*(y^3-d*x^3)) := by
  ring

theorem intersection (a b d x y : R) :
    (a^3+d*b^3)*(y^3-d*x^3)^2=
      (a*y^2+d*b*x^2)^3+d*(a*x+b*y)^3*(d*x^3+y^3)-
      3*d*(a*y^2+d*b*x^2)*(a*x+b*y)^2*x*y := by
  ring

end

variable {s n a b d x y r P D : ℤ}

/-- A cubic norm divisible by the pair sum, together with an
integral quotient on one linear section of that norm. -/
structure Section (s a b d x y r P D : ℤ) : Prop where
  ne : r≠0
  line : a*x+b*y=r
  norm : a^3+d*b^3=6*s*r
  diff : y^3-d*x^3=D*r
  last : a*y^2+d*b*x^2=2*P*r

namespace Section

theorem residual (h : Section s a b d x y r P D) :
    4*(4*P^3-3*s*D^2)=d*(d*x^3+y^3+3*(a*x-b*y)*D) := by
  have e := norm_identity a b d x y
  rw [h.line,h.norm,h.diff,h.last] at e
  have hr := h.ne
  apply mul_left_cancel₀ (show r^3≠0 by positivity)
  linear_combination e

theorem cubic (h : Section s a b d x y r P D) :
    2*(4*P^3-3*s*D^2)=d*(6*P*x*y-d*x^3-y^3) := by
  have e := intersection a b d x y
  rw [h.line,h.norm,h.diff,h.last] at e
  have hr := h.ne
  apply mul_left_cancel₀ (show r^3≠0 by positivity)
  linear_combination -e

theorem output (h : Section s a b d x y r P D) (par : 2∣s+D)
    (value : 4*(s^3-4*n)=d*(d*x^3+y^3+3*(a*x-b*y)*D)) :
    ∃ X Y : ℤ, X+Y=s ∧ X-Y=D ∧ n=X^3+Y^3+(-P)^3 := by
  obtain ⟨X,hX⟩ := par
  refine ⟨X,s-X,by ring,by omega,?_⟩
  apply mul_left_cancel₀ (by decide : (16:ℤ)≠0)
  have e := h.residual
  have z := value.trans e.symm
  rw [show D=2*X-s by omega] at z
  linear_combination -z

theorem plane (h : Section s a b d x y r P D) :
    b*D+2*P*x=y^2 ∧ a*D+d*x^2=2*P*y ∧
      2*b^2*P=a*b*y-a^2*x+6*s*x^2 ∧
      b^3*D=b^2*y^2-a*b*x*y+a^2*x^2-6*s*x^3 := by
  have e₁ : b*D+2*P*x=y^2 := by
    apply mul_right_cancel₀ h.ne
    linear_combination -b*h.diff-x*h.last+y^2*h.line
  have e₂ : a*D+d*x^2=2*P*y := by
    apply mul_right_cancel₀ h.ne
    linear_combination -a*h.diff+y*h.last-d*x^2*h.line
  have e₃ : 2*b^2*P=a*b*y-a^2*x+6*s*x^2 := by
    apply mul_right_cancel₀ h.ne
    linear_combination -b^2*h.last+(a*b*y-a^2*x)*h.line+x^2*h.norm
  exact ⟨e₁,e₂,e₃,by linear_combination b^2*e₁-x*e₃⟩

#print axioms residual
#print axioms cubic
#print axioms output
#print axioms plane
end Section
end ThreeCubesResearch.GUOpp
