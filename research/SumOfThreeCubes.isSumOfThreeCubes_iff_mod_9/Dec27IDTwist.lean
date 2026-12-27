import Mathlib

/-! A twist of the quadratic denominator construction.
The parameter k changes how two of the pair sums divide their product. -/

namespace ThreeCubesResearch.ID.Twist

variable {n k p l r d S t u b c : ℚ}

def equation (n k p l r : ℚ) : ℚ :=
  n*(9*k^2*p^3-6*k*p*(r+l^2)+(1+k)*l^3+3*l*r-n)+(1-k)*r^3

structure Mark (n k p l r d S t u b c : ℚ) : Prop where
  hp : p ≠ 0
  hk : k ≠ 0
  hd : d ≠ 0
  den : d = r^2+l*n
  total : d*S = n*(r+l^2)
  aux : d*t = n-l*r
  first : d*u = 3*k*p^2*n
  second : 3*p*b = l*S-r
  third : 3*k*p*c = l*S+r-n*t

namespace Mark
variable (H : Mark n k p l r d S t u b c)
include H

theorem lr : r*S = n*(1-l*t) := by
  apply mul_left_cancel₀ H.hd
  linear_combination r*H.total + n*l*H.aux - n*H.den

theorem lt : l*(S-n*t^2)=S^2-n*t ∧ r*(S-n*t^2)=n*(1-S*t) := by
  have hs : S=l+r*t := by
    apply mul_left_cancel₀ H.hd
    linear_combination H.total - l*H.den - r*H.aux
  constructor
  · linear_combination -S*hs - t*H.lr
  · linear_combination n*t*hs + H.lr

theorem pair : u*c = p*(S-n*t^2) := by
  have hc : n*(3*k*p*c) = d*(S-n*t^2) := by
    rw [H.third]
    linear_combination -S*H.den + n*t*H.aux - r*H.lr
  apply mul_left_cancel₀ H.hd
  linear_combination c*H.first + p*hc

theorem product : 3*u*b*c=S^3-n := by
  linear_combination 3*b*H.pair + (S-n*t^2)*H.second + S*H.lt.1 - H.lt.2

theorem norm : 3*k*u*c^2=n^2*t^3-3*n*S*t+S^3+n := by
  linear_combination 3*k*c*H.pair + (S-n*t^2)*H.third + S*H.lt.1 + H.lt.2

theorem defect : 3*k*p*d*(u+b+c-2*S)=equation n k p l r := by
  unfold equation
  linear_combination 3*k*p*H.first + k*d*H.second + d*H.third +
    ((1+k)*l-6*k*p)*H.total - n*H.aux + (1-k)*r*H.den

theorem sum (he : equation n k p l r=0) : u+b+c=2*S := by
  have h := H.defect.trans he
  exact sub_eq_zero.mp <| (mul_eq_zero.mp h).resolve_left
    (by have hp := H.hp; have hk := H.hk; have hd := H.hd; positivity)

theorem representation (he : equation n k p l r=0) :
    (S-b)^3+(S-c)^3+(S-u)^3=n ∧ (S-b)+(S-c)=u := by
  have h := H.sum he
  have hu : u=2*S-b-c := by linarith
  have hprod := H.product
  rw [hu] at hprod ⊢
  constructor
  · linear_combination -hprod
  · ring

end Mark

theorem formulas (hp : p ≠ 0) (hk : k ≠ 0) (hd : r^2+l*n ≠ 0) :
    Mark n k p l r (r^2+l*n) (n*(r+l^2)/(r^2+l*n)) ((n-l*r)/(r^2+l*n))
      (3*k*p^2*n/(r^2+l*n))
      ((l*(n*(r+l^2)/(r^2+l*n))-r)/(3*p))
      ((l*(n*(r+l^2)/(r^2+l*n))+r-n*((n-l*r)/(r^2+l*n)))/(3*k*p)) := by
  refine ⟨hp,hk,hd,rfl,?_,?_,?_,?_,?_⟩ <;> field_simp

theorem rational (he : n=9*k^2*p^3-6*k*p*(r+l^2)+(1+k)*l^3+3*l*r+(1-k)*r^3/n)
    (hn : n ≠ 0) (hpk : p*k ≠ 0) (hd : r^2+n*l ≠ 0) :
    ∃ x y z : ℚ, x^3+y^3+z^3=n ∧ x+y=3*k*p^2*n/(r^2+n*l) := by
  rw [mul_comm n l] at hd ⊢
  have hf : equation n k p l r=0 := by
    field_simp at he
    unfold equation
    linear_combination -he
  have H := formulas (n:=n) (r:=r) (l:=l) (left_ne_zero_of_mul hpk)
    (right_ne_zero_of_mul hpk) hd
  exact ⟨_,_,_,H.representation hf⟩

#print axioms Mark.norm
#print axioms Mark.representation
#print axioms rational

end ThreeCubesResearch.ID.Twist
