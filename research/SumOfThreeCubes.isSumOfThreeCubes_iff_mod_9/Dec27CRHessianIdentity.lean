import Dec27CRHessianBase

/-! Polynomial relation underlying the shifted norm construction. -/
namespace ThreeCubesResearch.CRHessian

set_option maxHeartbeats 6000000
set_option maxRecDepth 5000

theorem polynomial (h c k l : ℚ) :
    16*(G h c k)^3-8*phi h c k l (P h c k) (Q h c k)
      -54*phi h c k l c (-(1+k))-(Z h c k l)^2 =
    9*(4*c+2*h+k+3)^2*(disc h c k-l^2) := by
  unfold G P Q phi Z disc
  ring

theorem relation (n h t u : ℚ) :
    (Z h (C n h t u) (j n h t u) (L n t u))^2 +
    108*n^2*(W n h t u)^3 + 16*n^2*(V n h t u)^3 =
    16*(G h (C n h t u) (j n h t u))^3 := by
  have e := polynomial h (C n h t u) (j n h t u) (L n t u)
  rw [disc_eq, sub_self, mul_zero, phi_eq n h t u, phi_eq n h t u] at e
  unfold V W
  linear_combination -e

theorem extract {n g w v z a x y : ℚ} (hg : g ≠ 0)
    (e : z^2+108*n^2*(w^2)^3+16*n^2*v^3=16*g^3)
    (ha : g*a=3*n*w^2) (hy : g*y=n*v)
    (hx : 6*w*g*(2*x-a)=z) : x^3+y^3+(a-x)^3=n := by
  subst z
  apply mul_left_cancel₀ (show 16*g^3 ≠ 0 by positivity)
  linear_combination n*e +
    (4*((g*a)^2+(g*a)*(3*n*w^2)+(3*n*w^2)^2)+12*g^2*(2*x-a)^2)*ha +
    (16*((g*y)^2+(g*y)*(n*v)+(n*v)^2))*hy

theorem recover (n a x y : ℤ) (h t u w : ℚ)
    (hw : W n h t u=w^2)
    (hg : G h (C n h t u) (j n h t u)≠0)
    (ha : G h (C n h t u) (j n h t u)*a=3*n*w^2)
    (hy : G h (C n h t u) (j n h t u)*y=n*V n h t u)
    (hx : 6*w*G h (C n h t u) (j n h t u)*(2*x-a)=
      Z h (C n h t u) (j n h t u) (L n t u)) :
    x^3+y^3+(a-x)^3=n := by
  have e := relation n h t u
  rw [hw] at e
  exact_mod_cast extract hg e ha hy hx

theorem test : (1:ℤ)^3+1^3+(2-1)^3=3 := by
  apply recover 3 2 1 1 4 (-3) 4 36
  all_goals norm_num [G,C,j,M,W,A,V,P,Q,Z,L]

#print axioms polynomial
#print axioms relation
#print axioms extract
#print axioms recover
#print axioms test

end ThreeCubesResearch.CRHessian
