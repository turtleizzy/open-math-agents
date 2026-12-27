import Dec27IndexRepeated

/-! A cubic remainder after a varying pair sum and a nonconstant square factor. -/
namespace ThreeCubesResearch.CubicIndex

structure Vertical (t L J C : ℚ) : Prop where
  first : 4*L*(J+3-C-2*t)=1
  second : 3*(J+1)=t^2+2*t*C
  third : 3*J+1=t^2*C

namespace Vertical
variable {t L J C : ℚ}

def Q (t : ℚ) := t^2-4*t+6
def lam (t : ℚ) := 3*t*(t-2)/(4*(t-1)^2*Q t)
def shift (t : ℚ) := (t-1)^2*(t+2)/(3*(t-2))
def pole (t : ℚ) := (t^2-2)/(t*(t-2))
def level (t : ℚ) := t*(t+2)/(4*Q t)

theorem Qpos (t : ℚ) : 0 < Q t := by
  unfold Q
  linarith only [sq_nonneg (t-2)]

theorem params (h0 : t ≠ 0) (h1 : t ≠ 1) (h2 : t ≠ 2) :
    Vertical t (lam t) (shift t) (pole t) ∧ lam t*shift t=level t := by
  have hq := (Qpos t).ne'
  have e1 := sub_ne_zero.mpr h1
  have e2 := sub_ne_zero.mpr h2
  refine ⟨⟨?_,?_,?_⟩,?_⟩ <;>
    simp only [lam,shift,pole,level] <;> field_simp <;> (try unfold Q) <;> ring

theorem identity (a : Vertical t L J C) (U : ℚ) :
    L*(U-1)^3*(U-J)+U^3/4-L*J=L*U*(U-t)^2*(U-C) := by
  linear_combination -(U^3/4)*a.first + L*U^2*a.second - L*U*a.third

theorem residual (a : Vertical t L J C) {U r : ℚ} (hu : L*(U-J)=r^3) :
    4*(L*J-(r*(U-1))^3)-U^3=U*(U-t)^2*(4*L*(C-J)-4*r^3) := by
  linear_combination -4*a.identity U + (4*(U-1)^3-4*U*(U-t)^2)*hu

theorem triple (a : Vertical t L J C) {U r v : ℚ} (hu : L*(U-J)=r^3)
    (hv : 3*v^2=4*L*(C-J)-4*r^3) (h : ℚ) :
    (h*(U+v*(U-t))/2)^3+(h*(U-v*(U-t))/2)^3+(h*r*(U-1))^3=h^3*L*J := by
  linear_combination -(h^3/4)*a.residual hu + (h^3*U*(U-t)^2/4)*hv

theorem sextic (h t : ℚ) :
    let n := h^3*level t
    ((4*n-h^3)*t-8*n-h^3)^2=h^6+40*n*h^3-32*n^2 := by
  dsimp only [level]
  have hq := (Qpos t).ne'
  field_simp
  unfold Q
  ring

#print axioms params
#print axioms triple
#print axioms sextic

end Vertical
end ThreeCubesResearch.CubicIndex
