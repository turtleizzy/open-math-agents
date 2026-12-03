import MonicLineMirror

namespace ThreeCubesResearch.MonicLineMirrorSeven
open MonicLineMirror (level)

def r {R : Type*} [CommRing R] (s w : R) : R := -s^2+7*w^2
def v {R : Type*} [CommRing R] (s w : R) : R := -s^2+28*w^2
def t {R : Type*} [CommRing R] (s w : R) : R := 6*s^2+42*s*w+84*w^2

theorem norm_discriminant {R : Type*} [CommRing R] (s w : R) :
    (t s w)^2-8*(r s w)*(v s w)=28*(s+2*w)^2*(s+7*w)^2 := by
  unfold t r v; ring

theorem sextic {R : Type*} [CommRing R] (s w : R) :
    level (r s w) (v s w) (t s w) =
      3*(58*s^6+1428*s^5*w+13965*s^4*w^2+69972*s^3*w^3+
        192423*s^2*w^4+279888*s*w^5+171500*w^6) := by unfold level r v t; ring

theorem split_at_r {R : Type*} [CommRing R] (s w : R) :
    t s w+6*(r s w)=42*w*(s+3*w) := by unfold t r;ring

theorem split_at_v {R : Type*} [CommRing R] (s w : R) :
    t s w+6*(v s w)=42*w*(s+6*w) := by unfold t v;ring

theorem squarefree_seed : level (r (1:ℤ) 0) (v 1 0) (t 1 0)=2*3*29 := by decide

theorem separability_certificate {R : Type*} [CommRing R] (x : R) :
    (-x^4+x^3-2*x^2-2*x+1)*(-x^6-x^5+x^3-x^2-x)+
    (x^5+x^3+x^2+x-1)*(-6*x^5-5*x^4+3*x^2-2*x-1)=
    1+5*(-x^10-x^9-x^8-x^7-2*x^6+x^4+x^3-x^2) := by ring

theorem reduction_certificate {R : Type*} [CommRing R] (x : R) :
    level (r x 1) (v x 1) (t x 1) =
    (-x^6-x^5+x^3-x^2-x) + 5*(35*x^6+857*x^5+8379*x^4+41983*x^3+
      115454*x^2+167933*x+102900) := by unfold level r v t;ring

end ThreeCubesResearch.MonicLineMirrorSeven
#print axioms ThreeCubesResearch.MonicLineMirrorSeven.norm_discriminant
#print axioms ThreeCubesResearch.MonicLineMirrorSeven.sextic
#print axioms ThreeCubesResearch.MonicLineMirrorSeven.split_at_r
#print axioms ThreeCubesResearch.MonicLineMirrorSeven.split_at_v
#print axioms ThreeCubesResearch.MonicLineMirrorSeven.squarefree_seed
#print axioms ThreeCubesResearch.MonicLineMirrorSeven.separability_certificate
#print axioms ThreeCubesResearch.MonicLineMirrorSeven.reduction_certificate
