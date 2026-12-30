import Dec30LFGradient

/-! Explicit inverse for a simple dual root in any commutative ring. -/
namespace ThreeCubesResearch.LF

open scoped Classical
set_option maxHeartbeats 1800000

noncomputable section

variable {R : Type*} [CommRing R]


variable {n t a b c k x y z : R}

def den (n t a b c : R) := t^2*grad (t^3) (n*a^3) (n*b^3) (n*c^3)
def num (n t a b c : R) := -(n*a^2)*grad (n*a^3) (t^3) (n*b^3) (n*c^3)

theorem den_rotate (n t a b c : R) : den n t a b c=den n t b c a := by
  rw [den,den,grad_cyclic]

theorem dual_rotate (n t a b c : R) : dual n t a b c=dual n t b c a := by
  rw [dual,dual,disc_cyclic]

theorem dual_linear (f : dual n t a b c=0) :
    a*num n t a b c+b*num n t b c a+c*num n t c a b=t*den n t a b c := by
  have j := grad_euler (t^3) (n*a^3) (n*b^3) (n*c^3)
  unfold dual at f
  rw [f,mul_zero] at j
  unfold num den
  linear_combination -j

theorem dual_square (f : dual n t a b c=0) :
    t*num n t a b c ^ 2=n*a*den n t a b c ^ 2 := by
  have j := grad_identity (t^3) (n*a^3) (n*b^3) (n*c^3)
  unfold dual at f
  rw [f,mul_zero] at j
  unfold num den
  linear_combination (n*t*a)*j

theorem dual_divide (f : dual n t a b c=0) (e : den n t a b c*k=1) :
    t*(num n t a b c*k)^2=n*a := by
  calc
    _ = t*num n t a b c ^ 2*k^2 := by ring
    _ = n*a*(den n t a b c*k)^2 := by rw [dual_square f]; ring
    _ = n*a := by rw [e];ring

theorem dual_recover (f : dual n t a b c=0) (e : den n t a b c*k=1) :
    let A := num n t a b c*k
    let B := num n t b c a*k
    let C := num n t c a b*k
    A^3+B^3+C^3=n ∧ a*A+b*B+c*C=t ∧ t*A^2=n*a ∧ t*B^2=n*b ∧ t*C^2=n*c := by
  let A := num n t a b c*k
  let B := num n t b c a*k
  let C := num n t c a b*k
  have h : a*A+b*B+c*C=t := by
    unfold A B C
    linear_combination k*(dual_linear f) + t*e
  have p : t*A^2=n*a := dual_divide f e
  rw [dual_rotate] at f
  rw [den_rotate] at e
  have q : t*B^2=n*b := dual_divide f e
  rw [dual_rotate] at f
  rw [den_rotate] at e
  have r : t*C^2=n*c := dual_divide f e
  refine ⟨?_,h,p,q,r⟩
  have g : t*(A^3+B^3+C^3-n)=0 := by
    linear_combination A*p + B*q + C*r + n*h
  change A^3+B^3+C^3=n
  unfold den at e
  linear_combination t*grad (t^3) (n*c^3) (n*a^3) (n*b^3)*k*g - (A^3+B^3+C^3-n)*e

#print axioms dual_linear
#print axioms dual_square
#print axioms dual_recover

end
end ThreeCubesResearch.LF
