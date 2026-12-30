import Dec29FXUnitarySeed

/-! Critical values and the simple transfer roots. The polynomial
D*x = C+3*(t*(d+a*t²))² has d=2C³-nD³ and a=3C² A₀². -/

namespace ThreeCubesResearch.FX.Unitary.Seed

variable {R : Type*} [CommRing R]

def F (C d a t : R) := C+3*(t*(d+a*t^2))^2
def deriv (d a t : R) := 6*t*(d+a*t^2)*(d+3*a*t^2)

theorem increment (C d a t u : R) (s : u^2=0) :
    F C d a (t+u)=F C d a t+u*deriv d a t := by
  have g : (t+u)*(d+a*(t+u)^2)=t*(d+a*t^2)+u*(d+3*a*t^2) := by
    linear_combination a*(3*t+u)*s
  unfold F
  rw [g]
  unfold deriv
  linear_combination 3*(d+3*a*t^2)^2*s

theorem critical (C d a t : R) (g : d+3*a*t^2=0) :
    9*a*(F C d a t-C)= -4*d^3 := by
  unfold F
  linear_combination (4*d^2+15*d*a*t^2+9*a^2*t^4)*g

variable [IsDomain R] {C d a t u n D : R}

theorem simple (ch : (6:R)≠0) (e : (F C d a t)^3=n*D^3)
    (c : C^3 ≠ n*D^3) (q : (9*a*C-4*d^3)^3≠n*(9*a*D)^3) :
    deriv d a t ≠ 0 := by
  intro y
  unfold deriv at y
  rcases mul_eq_zero.mp y with y|y
  · have h : t*(d+a*t^2)=0 := mul_left_cancel₀ ch (by
      rw [←_root_.mul_assoc,y,mul_zero])
    apply c
    simpa [F,h] using e
  · apply q
    have k : 9*a*C-4*d^3=9*a*F C d a t := by
      linear_combination -(critical C d a t y)
    rw [k,mul_pow,e]
    ring

omit [IsDomain R] in
theorem transfer_factors (b : a*t^2+(C+u)^2*(C-u)=0)
    (r : d=2*C^3-u^3) :
    d+a*t^2=C*(C^2-C*u+u^2) ∧
    d+3*a*t^2= -C^3-3*C^2*u+3*C*u^2+2*u^3 := by
  constructor
  · linear_combination b+r
  · linear_combination 3*b+r

theorem transfer_simple (ch : (6:R)≠0) (b : a*t^2+(C+u)^2*(C-u)=0)
    (r : d=2*C^3-u^3) (c : C≠0) (p : C^3+u^3≠0) (q : C^3-u^3≠0)
    (k : -C^3-3*C^2*u+3*C*u^2+2*u^3≠0) :
    deriv d a t≠0 := by
  have h : C+u≠0 ∧ C^2-C*u+u^2≠0 := by
    rw [←mul_ne_zero_iff]
    convert p using 2
    ring
  have j : C-u≠0 := sub_ne_zero.mpr (fun l => q (by rw [l,sub_self]))
  have v : t≠0 := by
    intro y
    have o := mul_ne_zero (pow_ne_zero 2 h.1) j
    apply o
    simpa [y] using b
  unfold deriv
  rw [(transfer_factors b r).1,(transfer_factors b r).2]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero ch v) (mul_ne_zero c h.2)) k

theorem disjoint {P Q P' Q' X Y B : R} (c : (3:R)≠0)
    (b : B≠0) (x : X≠0) (y : Y≠0)
    (delta : P*Q'+P'*Q=3*B*X^2*Y) (p : P=0) : Q≠0 := by
  intro q
  rw [p,q,zero_mul,mul_zero,zero_add] at delta
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero c b) (pow_ne_zero 2 x)) y delta.symm

#print axioms increment
#print axioms critical
#print axioms simple
#print axioms transfer_factors
#print axioms transfer_simple
#print axioms disjoint

end ThreeCubesResearch.FX.Unitary.Seed
