import Dec29MapThreeDifferentiate

/-! Divisibility bounds for the translated term and the two logarithmic derivatives. -/
namespace ThreeCubesResearch.MapThree

open Polynomial

variable {K : Type*} [Field K] [CharP K 3]
noncomputable section
local notation "R" => Polynomial (K[X])

variable {A B V U W H : Polynomial (K[X])}
variable {a r b k : ℕ}


omit [CharP K 3] in
theorem times {P Q : R} (hp : X^a ∣ P) (hq : X^b ∣ Q) :
    X^(a+b) ∣ P*Q := by
  rw [pow_add]
  exact mul_dvd_mul hp hq

omit [CharP K 3] in
theorem Equation.order_W (h : Equation A U V W H)
    (hA : Vanish A a) (hU : Vanish U r) (hV : Vanish V b)
    (hH : X^1 ∣ H) (h1 : 3*k≤3*a+1) (h2 : 3*k≤2*r) (h3 : 3*k≤r+2*b) :
    X^k ∣ W := by
  apply root_order
  have e : W^3=A^3*H-U^2*(1+W)-U*V^2 := by
    unfold Equation at h
    linear_combination h
  rw [e]
  apply dvd_sub
  · apply dvd_sub
    · exact power_bound (times hA.cube.dvd hH) h1
    · exact dvd_mul_of_dvd_left (power_bound hU.sq.dvd h2) _
  · exact power_bound (times hU.dvd hV.sq.dvd) h3

theorem order_two : Vanish (2:R) 0 := by
  apply order_zero
  have h3 : (3:K[X])=0 := by simpa using CharP.cast_eq_zero K[X] 3
  have e : eval (0:K[X]) (2:R)=2 := by
    rw [← one_add_one_eq_two,eval_add,eval_one,one_add_one_eq_two]
  rw [e]
  intro he
  exact one_ne_zero (show (1:K[X])=0 by linear_combination h3-he)

theorem Equation.small (h : Equation A U V W H)
    (hA : Vanish A a) (hU : Vanish U r) (hV : Vanish V b)
    (hH : X^1 ∣ H) (hj : Vanish (area U V) (1+2*a))
    (hr : r=a+1) (ha : 2≤a) (hb : 2*b≤r) : False := by
  have hW : X^b ∣ W := h.order_W hA hU hV hH (by omega) (by omega) (by omega)
  have left := (((order_two.mul hU).mul hV).mul hj)
  apply left.nxt
  rw [h.left]
  apply dvd_sub
  · exact power_bound (times hU.sq.dvd (area_order hW hU.dvd)) (by omega)
  · exact power_bound (times hA.cube.dvd (area_order hH hU.dvd)) (by omega)

theorem Equation.large (h : Equation A U V W H)
    (hA : Vanish A a) (hU : Vanish U r) (hV : Vanish V b)
    (hH : X^1 ∣ H) (hj : Vanish (area U V) (1+2*a))
    (hr : r=a+1) (ha : 2≤a) (hb : r<2*b) : False := by
  have hW : X^(r-b) ∣ W :=
    h.order_W hA hU hV hH (by omega) (by omega) (by omega)
  have h1 : X ∣ W := by
    simpa only [pow_one] using h.order_W (k:=1) hA hU hV hH
      (by omega) (by omega) (by omega)
  have hw : Vanish (1+W) 0 := order_zero (by simp [dvd_X.mp h1])
  have left := (((order_two.mul hU).mul hw).mul hj)
  apply left.nxt
  rw [h.right]
  apply dvd_sub
  · apply dvd_sub
    · exact power_bound (times hA.cube.dvd (area_order hH hV.dvd)) (by omega)
    · exact power_bound (times hU.sq.dvd (area_order hW hV.dvd)) (by omega)
  · exact power_bound (times hV.sq.dvd hj.dvd) (by omega)

#print axioms Equation.order_W
#print axioms Equation.small
#print axioms Equation.large
end

end ThreeCubesResearch.MapThree
