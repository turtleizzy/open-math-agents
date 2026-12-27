import Dec26GUOppRow

/-! Two integral changes of the determinant-one parameters. -/
namespace ThreeCubesResearch.GUOpp.Row

def step₁ (a b x y u : ℤ) :=
  4*(b*x)^2+a*y*(a*x+b*y+2)-4*x^2*y*u

def step₂ (a b x y u : ℤ) :=
  2*x*y^2*u-(a*y)^2-b*x*(a*x+b*y-2)

variable {a b x y u h : ℤ}

theorem first (g : Row a b x y u) :
    step₁ a b x y u*(a*x+b*y)=4*(b*x)^2-a*y := by
  unfold step₁
  linear_combination (-3*a^2*x*y-a*b*y^2-a*y+4*b^2*x^2)*g.det-4*x^2*y*g.norm

theorem second (g : Row a b x y u) :
    step₂ a b x y u*(a*x+b*y)=(a*y)^2+b*x := by
  unfold step₂
  linear_combination (a^2*y^2-a*b*x^2-3*b^2*x*y+b*x)*g.det+2*x*y^2*g.norm

theorem exchange₁ (g : Row a b x y u) (e : h*(a*x+b*y)=4*(b*x)^2-a*y) :
    (a*x+b*y)*((a+2*b*h)*x+b*(y+2*x*h))=1+16*(b*x)^3 := by
  linear_combination (a*x-b*y+1)*g.det+4*b*x*e

theorem exchange₂ (g : Row a b x y u) (e : h*(a*x+b*y)=(a*y)^2+b*x) :
    (a*x+b*y)*(a*(x-2*y*h)+(b-2*a*h)*y)=1-4*(a*y)^3 := by
  linear_combination (a*x-b*y+1)*g.det-4*a*y*e

theorem move₁ (g : Row a b x y u) (e : h*(a*x+b*y)=4*(b*x)^2-a*y) :
    Row (a+2*b*h) b x (y+2*x*h)
      (u+2*b*h*(a*(a+2*b*h)-4*b^3*x)) := by
  let r := a*x+b*y
  let t := (a+2*b*h)*x+b*(y+2*x*h)
  have ex : r*t=1+16*(b*x)^3 := g.exchange₁ e
  have de : (a+2*b*h)*x-b*(y+2*x*h)=1 := by linear_combination g.det
  have de₁ : 2*x*(a+2*b*h)=t+1 := by unfold t;linear_combination de
  have add : t+r+2=2*x*(a+(a+2*b*h)) := by unfold t r;linear_combination -2*g.det
  have sm : (a+2*b*h)+a=2*x*(a*(a+2*b*h)-4*b^3*x) := by
    linear_combination -2*(a+b*h)*g.det-2*b*e
  have q : (2*x)^3*u=r^2+3*r+3+t := by
    apply mul_left_cancel₀ g.ne
    unfold r at *
    linear_combination (2*x)^3*g.norm+g.norm₁-ex
  have q' : (2*x)^3*(u+2*b*h*(a*(a+2*b*h)-4*b^3*x))=t^2+3*t+3+r := by
    have dt : t-r=4*b*x*h := by unfold t r;ring
    linear_combination q-(t+r+2)*dt-4*b*x*h*add-8*b*x^2*h*sm
  refine ⟨de,?_⟩
  by_cases hx : x=0
  · subst x
    have da := g.det
    have ee : b*h= -a := by
      have y0 : y≠0 := by intro z;rw [z] at da;norm_num at da
      apply mul_right_cancel₀ y0
      linear_combination e
    have z : a+2*b*h= -a := by linear_combination 2*ee
    rw [z]
    simp only [mul_zero,zero_mul,zero_add,add_zero]
    rw [show 2*b*h= -2*a by linear_combination 2*ee]
    linear_combination g.norm-2*a^3*da
  apply mul_left_cancel₀ (show (2*x)^3≠0 by positivity)
  have hn : (2*x)^3*((a+2*b*h)^3+2*b^3)=(t+1)^3+16*(b*x)^3 := by
    rw [←de₁]
    ring
  change (2*x)^3*(t*_)=_
  linear_combination t*q'-hn+ex

theorem move₂ (g : Row a b x y u) (e : h*(a*x+b*y)=(a*y)^2+b*x) :
    Row a (b-2*a*h) (x-2*y*h) y
      (u+4*a*h*(b*(b-2*a*h)+a^3*y)) := by
  let r := a*x+b*y
  let t := a*(x-2*y*h)+(b-2*a*h)*y
  have ex : r*t=1-4*(a*y)^3 := g.exchange₂ e
  have de : a*(x-2*y*h)-(b-2*a*h)*y=1 := by linear_combination g.det
  have de₁ : 2*y*(b-2*a*h)=t-1 := by unfold t;linear_combination -de
  have add : t+r-2=2*y*(b+(b-2*a*h)) := by unfold t r;linear_combination 2*g.det
  have sm : (b-2*a*h)+b= -2*y*(b*(b-2*a*h)+a^3*y) := by
    linear_combination 2*(a*h-b)*g.det-2*a*e
  have q : 4*y^3*u=r^2-3*r+3-t := by
    apply mul_left_cancel₀ g.ne
    unfold r at *
    linear_combination 4*y^3*g.norm+g.norm₂+ex
  have q' : 4*y^3*(u+4*a*h*(b*(b-2*a*h)+a^3*y))=t^2-3*t+3-r := by
    have dt : t-r= -4*a*y*h := by unfold t r;ring
    linear_combination q-(t+r-2)*dt+4*a*y*h*add+8*a*y^2*h*sm
  refine ⟨de,?_⟩
  by_cases hy : y=0
  · subst y
    have da := g.det
    have ee : a*h=b := by
      have x0 : x≠0 := by intro z;rw [z] at da;norm_num at da
      apply mul_right_cancel₀ x0
      linear_combination e
    have z : b-2*a*h= -b := by linear_combination -2*ee
    rw [z]
    simp only [mul_zero,zero_mul,add_zero]
    rw [show 4*a*h=4*b by linear_combination 4*ee]
    linear_combination g.norm-4*b^3*da
  apply mul_left_cancel₀ (show 4*y^3≠0 by positivity)
  have hn : 4*y^3*(a^3+2*(b-2*a*h)^3)=(t-1)^3+4*(a*y)^3 := by
    rw [←de₁]
    ring
  change 4*y^3*(t*_)=_
  linear_combination t*q'-hn-ex

#print axioms move₁
#print axioms move₂
end ThreeCubesResearch.GUOpp.Row
