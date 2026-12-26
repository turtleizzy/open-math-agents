import Dec26SexticAux

/-! A depressed cubic in new coordinates. At the column mapping to
the first axis, its covariants depend only on the determinant. -/

namespace ThreeCubesResearch.SexticCubic

def dep (b c u v : ℚ) := u^3+b*u*v^2+c*v^3
def mix (b c u v w t : ℚ) :=
  3*u^2*w+b*(v^2*w+2*u*v*t)+3*c*v^2*t

def disc₀ (a b c d : ℚ) :=
  b^2*c^2-4*a*c^3-4*b^3*d-27*a^2*d^2+18*a*b*c*d
def val₀ (a b c d p q : ℚ) := a*p^3+b*p^2*q+c*p*q^2+d*q^3
def hes₀ (a b c d p q : ℚ) :=
  (b^2-3*a*c)*p^2+(b*c-9*a*d)*p*q+(c^2-3*b*d)*q^2
def jac₀ (a b c d p q : ℚ) :=
  (3*a*p^2+2*b*p*q+c*q^2)*((b*c-9*a*d)*p+2*(c^2-3*b*d)*q)-
  (b*p^2+2*c*p*q+3*d*q^2)*(2*(b^2-3*a*c)*p+(b*c-9*a*d)*q)

theorem expand_dep (b c u v w t X Y : ℚ) :
    dep b c (u*X+w*Y) (v*X+t*Y) =
      val₀ (dep b c u v) (mix b c u v w t) (mix b c w t u v) (dep b c w t) X Y := by
  unfold dep val₀ mix
  ring

theorem change_hessian (b c u v w t : ℚ) :
    hes₀ (dep b c u v) (mix b c u v w t) (mix b c w t u v) (dep b c w t) t (-v) =
      -3*b*(u*t-v*w)^4 := by
  unfold hes₀ dep mix
  ring

set_option maxHeartbeats 1700000 in
theorem change_jacobian (b c u v w t : ℚ) :
    jac₀ (dep b c u v) (mix b c u v w t) (mix b c w t u v) (dep b c w t) t (-v) =
      -27*c*(u*t-v*w)^6 := by
  unfold jac₀ dep mix
  ring

set_option maxHeartbeats 2500000 in
theorem change_disc (b c u v w t : ℚ) :
    disc₀ (dep b c u v) (mix b c u v w t) (mix b c w t u v) (dep b c w t) =
      (u*t-v*w)^6*(-4*b^3-27*c^2) := by
  unfold disc₀ dep mix
  ring

theorem depress {b c u v n : ℚ} (hi : dep b c u v= -n) (hn : n≠0) :
    ∃ w t B C : ℚ, u*t-v*w=1 ∧ mix b c u v w t=0 ∧ mix b c w t u v=B ∧
    dep b c w t=C ∧ 4*n*B^3-27*n^2*C^2= -4*b^3-27*c^2 := by
  let w := (2*b*u*v+3*c*v^2)/(3*n)
  let t := -(3*u^2+b*v^2)/(3*n)
  have hd : u*t-v*w=1 := by
    unfold w t
    unfold dep at hi
    field_simp
    linear_combination -3*hi
  have hm : mix b c u v w t=0 := by
    unfold mix w t
    field_simp
    ring
  refine ⟨w,t,_,_,hd,hm,rfl,rfl,?_⟩
  have h := change_disc b c u v w t
  rw [hi,hm,hd] at h
  unfold disc₀ at h
  linear_combination h

theorem pull_back {n b c u v w t A B : ℚ} (hi : dep b c u v= -n)
    (hj : dep b c w t= -n)
    (hi' : mix b c u v w t=B+6*n) (hj' : mix b c w t u v=A+6*n) :
    F n A B t (-v)=(u*t-v*w)^3 ∧
    H n A B t (-v)= -3*b*(u*t-v*w)^4 ∧
    G n A B t (-v)= -27*c*(u*t-v*w)^6 := by
  have e := (expand_dep b c u v w t t (-v)).symm
  have h := change_hessian b c u v w t
  have g := change_jacobian b c u v w t
  rw [hi,hj,hi',hj'] at e h g
  refine ⟨?_,?_,?_⟩
  · unfold val₀ dep at e
    unfold F
    linear_combination e
  · unfold hes₀ at h
    unfold H
    linear_combination h
  · unfold jac₀ at g
    unfold G
    linear_combination g

#print axioms change_disc
#print axioms depress
#print axioms pull_back

end ThreeCubesResearch.SexticCubic
