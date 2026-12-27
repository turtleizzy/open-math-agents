import Dec26RSCover

/-! An integral Pell transformation on the varying quadratic twists. -/
namespace ThreeCubesResearch.RaySufficiency.IntegralPell

variable {R : Type*} [CommRing R]

def curve (n k z x : R) := x^3-27*k^2*n*z*x-27*k^3*n*(n+z^3)
def znew (n k z B : R) := z-3*k*(n-z^3)*B^2
def xnew (n k z x y A B : R) :=
  x*A^2+2*y*A*B+(x^2-9*k^2*n*z)*B^2
def ynew (n k z x y A B : R) :=
  y*A^3+3*(x^2-9*k^2*n*z)*A^2*B+3*y*x*A*B^2+y^2*B^3

set_option maxHeartbeats 1000000 in
theorem transform {n k z x y A B : R} (he : y^2=curve n k z x)
    (hp : A^2-(x+3*k*z^2)*B^2=1) :
    (ynew n k z x y A B)^2 =
        curve n k (znew n k z B) (xnew n k z x y A B) := by
  let c := z*A^2-(3*k*n+x*z)*B^2
  let d := A^2-(x+3*k*z^2)*B^2
  have hc : c=znew n k z B := by
    unfold c znew
    linear_combination z*hp
  have hd : d=1 := hp
  have h :
      (ynew n k z x y A B)^2 =
        (xnew n k z x y A B)^3+n*(-3*k*c)^3+n^2*(-3*k*d)^3-
        3*n*(xnew n k z x y A B)*(-3*k*c)*(-3*k*d) := by
    unfold c d ynew xnew
    unfold curve at he
    linear_combination (A^6-6*A^4*B^2*x-6*A^3*B^3*y+
      54*A^2*B^4*k^2*n*z+3*A^2*B^4*x^2+6*A*B^5*x*y+
      B^6*(-27*k^3*n^2-27*k^3*n*z^3-27*k^2*n*x*z+x^3+y^2))*he
  rw [hc,hd] at h
  rw [h]
  unfold curve
  ring

theorem seed {n k a b c z : R}
    (ht : 2*a*b+n*c^2= -3*k*z) (hr : 2*a*c+b^2= -3*k) :
    (a^3+n*b^3+n^2*c^3-3*n*a*b*c)^2=curve n k z (a^2+2*n*b*c) := by
  have h :
      (a^3+n*b^3+n^2*c^3-3*n*a*b*c)^2=
      (a^2+2*n*b*c)^3+n*(2*a*b+n*c^2)^3+n^2*(2*a*c+b^2)^3-
      3*n*(a^2+2*n*b*c)*(2*a*b+n*c^2)*(2*a*c+b^2) := by ring
  rw [ht,hr] at h
  rw [h]
  unfold curve
  ring

theorem normProduct {n k z x y A B : R} (he : y^2=curve n k z x)
    (hp : A^2-(x+3*k*z^2)*B^2=1) :
    n-(znew n k z B)^3=(n-z^3)*
        (A^6-3*x*A^4*B^2+3*(x^2-9*k^2*n*z)*A^2*B^4-y^2*B^6) := by
  have ha : A^2=1+(x+3*k*z^2)*B^2 := by linear_combination hp
  rw [show A^6=(A^2)^3 by ring,show A^4=(A^2)^2 by ring,ha,he]
  unfold znew curve
  ring

#print axioms transform
#print axioms seed
#print axioms normProduct

end ThreeCubesResearch.RaySufficiency.IntegralPell
