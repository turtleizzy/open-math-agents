import Dec26SexticBasis
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! An explicit second point of the depressed cubic with prescribed
values of the two chord invariants. -/

namespace ThreeCubesResearch.SexticCubic

variable {n b c x y : ℚ}

theorem chord_linear (hn : n≠0) (hx : x≠0)
    (he : 4*n*b^3-27*n^2*c^2=y^2+4*n*x^3)
    (hd : 9*n*c*x-y*(2*b+x)≠0) :
    ∃ X Y : ℚ, Y≠0 ∧
      3*n*(X^2+X+1)=(b-x)*Y^2 ∧
      (2*b+x)*X+(b-x)+3*c*Y=0 ∧
      3*n*x*X+y*Y+3*n*(b+x)=0 := by
  let d := 9*n*c*x-y*(2*b+x)
  let w := y*(b-x)-9*n*c*(b+x)
  let t := 6*n*(b^2+b*x+x^2)
  have hd' : d≠0 := hd
  have ht : t≠0 := by
    have pos : 0<b^2+b*x+x^2 := by nlinarith [sq_nonneg (2*b+x),sq_pos_of_ne_zero hx]
    exact mul_ne_zero (mul_ne_zero (by decide) hn) pos.ne'
  refine ⟨w/d,t/d,div_ne_zero ht hd',?_,?_,?_⟩
  · have aux : 3*n*(w^2+w*d+d^2)=(b-x)*t^2 := by
      unfold w t d
      linear_combination -9*n*(b^2+b*x+x^2)*he
    field_simp
    linear_combination aux
  · field_simp
    unfold w t d
    ring
  · field_simp
    unfold w t d
    ring

theorem choose_sign (hn : n≠0) (hx : x≠0)
    (he : 4*n*b^3-27*n^2*c^2=1+4*n*x^3)
    (hne : 2+9*n*x^3≠0) :
    ∃ y : ℚ, (y=1 ∨ y= -1) ∧ 9*n*c*x-y*(2*b+x)≠0 := by
  by_cases h₁ : 9*n*c*x-1*(2*b+x)=0
  · refine ⟨-1,Or.inr rfl,?_⟩
    intro h₂
    have hc : c=0 := by
      have e : 9*n*c*x=0 := by linear_combination h₁/2+h₂/2
      exact (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_right hx)).resolve_left
        (mul_ne_zero (by decide) hn)
    have hb : b= -x/2 := by linear_combination (h₂-h₁)/4
    rw [hb,hc] at he
    apply hne
    linear_combination -2*he
  · exact ⟨1,Or.inl rfl,h₁⟩

theorem chord (hn : n≠0) (hx : x≠0)
    (he : 4*n*b^3-27*n^2*c^2=1+4*n*x^3)
    (hne : 2+9*n*x^3≠0) :
    ∃ X Y y : ℚ, Y≠0 ∧ (y=1 ∨ y= -1) ∧
      -n*X^3+b*X*Y^2+c*Y^3= -n ∧
      L n (-3*n*X^2+b*Y^2-6*n) (-3*n*X-6*n)=x*Y^2 ∧
      M n (-3*n*X^2+b*Y^2-6*n) (-3*n*X-6*n)=y*Y^3 := by
  obtain ⟨y,hy,hd⟩ := choose_sign hn hx he hne
  have hy' : y^2=1 := by rcases hy with rfl|rfl <;> norm_num
  obtain ⟨X,Y,hY,e₁,e₂,e₃⟩ := chord_linear hn hx (by rw [hy']; exact he) hd
  refine ⟨X,Y,y,hY,hy,?_,?_,?_⟩
  · linear_combination -(X-1)/3*e₁+Y^2/3*e₂
  · unfold L
    linear_combination -e₁
  · unfold M
    linear_combination (3*n*X+3*n)*e₁-Y^2*e₃

#print axioms chord_linear
#print axioms chord

end ThreeCubesResearch.SexticCubic
