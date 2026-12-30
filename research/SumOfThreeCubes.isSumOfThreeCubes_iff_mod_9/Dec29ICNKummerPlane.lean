import Mathlib

/-! A degree-three map from a genus-two curve to a plane section,
with a second elliptic quotient. All identities are over the rationals. -/

namespace ThreeCubesResearch.ICN.Kummer

def A (n u : ℚ) := n-u^3
def B (u t : ℚ) := u^2*t
def L (n u t : ℚ) := n*u*t^2
def C (n u t : ℚ) := (A n u)^2+4*n*(n+u^3)*t^3
def J (l w : ℚ) := w^2-4*l
def G (l c w : ℚ) := c-4*w^3+12*l*w

theorem plane (n u t a d : ℚ) (ha : a ≠ 0) :
    a^3*(4*(A n u/a-B u t)^3-12*L n u t*(A n u/a-B u t)-
        C n u t-3*(A n u*d/a)^2) =
      (A n u)^2*(4*n-a^3-4*(u+t*a)^3-3*a*d^2) := by
  unfold C A B L
  field_simp
  ring

theorem cover {l c w y v Y : ℚ} (hJ : J l w ≠ 0)
    (hy : y^2=J l w*G l c w) (hv : 3*J l w*v=c-w^3)
    (hY : 3*J l w*Y=(w+2*v)*y) :
    3*Y^2=4*v^3-12*l*v-c := by
  have h : 3*J l w*(v-w)=G l c w := by
    unfold J G at *
    linear_combination hv
  have hw : 3*Y^2=(v-w)*(w+2*v)^2 := by
    apply mul_left_cancel₀ (show 3*(J l w)^2≠0 from
      mul_ne_zero (by norm_num) (pow_ne_zero _ hJ))
    linear_combination (3*J l w*Y+(w+2*v)*y)*hY +
      (w+2*v)^2*hy - J l w*(w+2*v)^2*h
  unfold J at hv
  linear_combination hw - hv

theorem other_cover {l c w y : ℚ} (hy : y^2=J l w*G l c w) :
    (y*(w^2-l))^2=((w^3-3*l*w)^2-4*l^3)*(c-4*(w^3-3*l*w)) := by
  unfold J G at hy
  linear_combination (w^2-l)^2*hy

theorem descend {n u t a d : ℚ} (ha : a≠0) (hA : A n u ≠ 0)
    (h : 3*(A n u*d/a)^2 = 4*(A n u/a-B u t)^3-
          12*L n u t*(A n u/a-B u t)-C n u t) :
    ((a+d)/2)^3+((a-d)/2)^3+(u+t*a)^3=n := by
  have hg := plane n u t a d ha
  rw [← h,sub_self,mul_zero] at hg
  have hh := (mul_eq_zero.mp hg.symm).resolve_left (pow_ne_zero _ hA)
  linear_combination -hh/4

#print axioms plane
#print axioms cover
#print axioms other_cover
#print axioms descend
end ThreeCubesResearch.ICN.Kummer
