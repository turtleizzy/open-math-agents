import MidpointRealChamber
import MidpointPrimeDirections

/-! In the real chamber a < 0, b,c > |a|, every nonzero point of
the Fermat cone has strictly positive directional derivative. -/
namespace ThreeCubesResearch.MidpointCompactChamber
open MidpointPrimeDirections

def first (a b c x y z : ℝ) := a*x^2+b*y^2+c*z^2

theorem cube_norm (y z : ℝ) : (y^3+z^3)^2 ≤ (y^2+z^2)^3 := by
  have gap : 0≤y^2*z^2*((y-z)^2+2*y^2+2*z^2) := by positivity
  nlinarith only [gap]

theorem fermat_bound (x y z : ℝ) (level : cubes x y z=0) : x^2≤y^2+z^2 := by
  have eq : x^3= -(y^3+z^3) := by dsimp [cubes] at level; linarith
  have h : (x^2)^3≤(y^2+z^2)^3 := by
    calc
      _ = (x^3)^2 := by ring
      _ = (y^3+z^3)^2 := by rw [eq];ring
      _ ≤ _ := cube_norm y z
  by_contra! smaller
  have bad := pow_lt_pow_left₀ smaller (by positivity : 0≤y^2+z^2) (by decide : 3≠0)
  linarith

theorem positive_polar (a b c x y z : ℝ) (neg : a<0) (hb : -a<b) (hc : -a<c)
    (level : cubes x y z=0) (nz : x≠0 ∨ y≠0 ∨ z≠0) : 0<first a b c x y z := by
  have ux := fermat_bound x y z level
  have yz : y≠0 ∨ z≠0 := by
    by_contra! v
    rw [v.1,v.2] at ux
    have zero : x=0 := by nlinarith [sq_nonneg x]
    tauto
  have low := mul_le_mul_of_nonpos_left ux (le_of_lt neg)
  dsimp [first]
  rcases yz with yy|zz
  · nlinarith only [low, mul_pos (show 0<a+b by linarith) (sq_pos_of_ne_zero yy),
      mul_nonneg (show 0≤a+c by linarith) (sq_nonneg z)]
  · nlinarith only [low, mul_nonneg (show 0≤a+b by linarith) (sq_nonneg y),
      mul_pos (show 0<a+c by linarith) (sq_pos_of_ne_zero zz)]

theorem middle_derivative (h s : ℝ) :
    ¬(0<h*s ∧ 0<h*(h-s) ∧ 0<s*(s-h)) := by
  rintro ⟨w,x,y⟩
  nlinarith only [mul_pos (mul_pos w x) y,sq_nonneg (h*s*(h-s))]

theorem ordinary_roots (a b c x y z h s : ℝ) (neg : a<0) (hb : -a<b) (hc : -a<c)
    (lead : 0<cubes a b c) (hr : h≠0) (lev : cubes x y z=0)
    (mid : 3*first a b c x y z=h*s*cubes a b c)
    (second : 3*(a^2*x+b^2*y+c^2*z)= -(h+s)*cubes a b c) : False := by
  have formula (t : ℝ) :
      cubes (x+t*a) (y+t*b) (z+t*c)=cubes a b c*t*(t-h)*(t-s) := by
    dsimp [first,cubes] at *
    linear_combination lev+t*mid+t^2*second
  have nonzero (t : ℝ) : x+t*a≠0 ∨ y+t*b≠0 ∨ z+t*c≠0 := by
    by_contra! v
    have xx : x= -t*a := by linarith [v.1]
    have yy : y= -t*b := by linarith [v.2.1]
    have zz : z= -t*c := by linarith [v.2.2]
    have prod : (-t)^3*cubes a b c=0 := by
      rw [xx,yy,zz] at lev;dsimp [cubes] at *;linear_combination lev
    have tzero : t=0 := by
      by_contra nt
      exact (mul_ne_zero (pow_ne_zero 3 (neg_ne_zero.mpr nt)) (ne_of_gt lead)) prod
    subst t
    simp at xx yy zz
    have ht := formula h
    rw [xx,yy,zz] at ht
    have hp : h^3*cubes a b c=0 := by dsimp [cubes] at *;linear_combination ht
    exact (mul_ne_zero (pow_ne_zero 3 hr) (ne_of_gt lead)) hp
  have pol (t : ℝ) (root : t=0 ∨ t=h ∨ t=s) :
      0 < 3*first a b c (x+t*a) (y+t*b) (z+t*c) := by
    apply mul_pos (by norm_num)
    apply positive_polar a b c _ _ _ neg hb hc _ (nonzero t)
    rw [formula]
    rcases root with rfl|rfl|rfl <;> ring
  have deriv (t : ℝ) : 3*first a b c (x+t*a) (y+t*b) (z+t*c)=
      (3*t^2-2*(h+s)*t+h*s)*cubes a b c := by
    dsimp [cubes,first] at *
    linear_combination mid+2*t*second
  have u := pol 0 (Or.inl rfl)
  have v := pol h (Or.inr (Or.inl rfl))
  have w := pol s (Or.inr (Or.inr rfl))
  rw [deriv] at u v w
  have raw₁ := (mul_pos_iff_of_pos_right lead).mp u
  have raw₂ := (mul_pos_iff_of_pos_right lead).mp v
  have raw₃ := (mul_pos_iff_of_pos_right lead).mp w
  apply middle_derivative h s
  exact ⟨by nlinarith,by nlinarith,by nlinarith⟩

#print axioms cube_norm
#print axioms positive_polar
#print axioms ordinary_roots
end ThreeCubesResearch.MidpointCompactChamber
