import Dec29ICNTorusLift

/-! A two-parameter cubic norm identity and the second degree-three quotient. -/
namespace ThreeCubesResearch.ICN.Torus.Lift

variable {R : Type*} [CommRing R]

/-- The two specializations used for the endpoint tests are n=3u and n=9u. -/
theorem norm_identity {l u n : R} (h : l*(l-1-3*u+n)=u^3) :
    nm (l-u) u 0 n=l*nm (1+u) 1 1 n := by
  unfold nm
  linear_combination (l+1-n)*h

theorem adjugate {l u n θ : R} (h : l*(l-1-3*u+n)=u^3) (e : θ^3=n) :
    (l-u+u*θ)*(1+2*u-n-l+u*θ)*(1+u+θ+θ^2)= -u*nm (1+u) 1 1 n := by
  have a : (l-u+u*θ)*(1+2*u-n-l+u*θ)=
      -u*((1+u)^2-n+(n-1-u)*θ-u*θ^2) := by
    linear_combination -h
  rw [a]
  unfold nm
  linear_combination (u^2*θ+2*u^2+u-u*n)*e

/-- In this convention u is the negative Fourier product on the cyclic quotient. -/
def q (u : R) := 1-6*u+3*u^2+u^3
def d (u : R) := (1-6*u)^2+4*u^3
def j (u : R) := 2-6*u-u^3

theorem second_quotient (u : R) :
    (27*u^3)^2+4*(q u)^3=d u*(j u)^2 := by
  unfold q d j
  ring

theorem quadratic {l u : R} (h : l*(l-1+6*u)=u^3) :
    (2*l-1+6*u)^2=d u := by
  unfold d
  linear_combination 4*h

theorem fourier {a b u l : R}
    (h : a^3+b^3+1+6*a*b=0) (v : u= -(a*b)) (w : l= -(a^3)) :
    l*(l-1+6*u)=u^3 := by
  rw [v,w]
  linear_combination a^3*h

theorem radical {a : R} (h : a^3=3) :
    (4+3*a+2*a^2)^3-12*(4+3*a+2*a^2)^2-6*(4+3*a+2*a^2)-1=0 := by
  linear_combination (8*a^3+36*a^2+54*a+51)*h

#print axioms norm_identity
#print axioms adjugate
#print axioms second_quotient
#print axioms quadratic
#print axioms fourier
#print axioms radical
end ThreeCubesResearch.ICN.Torus.Lift
