import Mathlib.Tactic

/-! A moving split-cubic chart and its degree-three transfer.
The identities are homogeneous before taking primitive coordinates. -/

namespace ThreeCubesResearch.AGI.SplitChart

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def h (n u r : ℤ) := n - u^3 - 2*r^3
def M (n u r : ℤ) := (h n u r)^2 + 9*n*r^3
def D (n u r : ℤ) := 3*u*r*M n u r
def P (n u r : ℤ) := -27*n*u^3*r^3
def Q (n u r : ℤ) := 2*(h n u r)^3 - 27*n*r^3*(u^3+2*r^3)
def R (n u r : ℤ) := 9*n*u*r^2*(h n u r+3*r^3)

def H (p q : ℤ) := 3*p^2+q^2
def X (p q : ℤ) := 9*p*(p^2-q^2)+q*(9*p^2-q^2)
def Y (p q : ℤ) := 9*p*(p^2-q^2)-q*(9*p^2-q^2)
def Z (p q t : ℤ) := 6*t*H p q

theorem level (n u r : ℤ) :
    4*n*(D n u r)^3 =
      P n u r*((P n u r)^2-(Q n u r)^2) + 4*(R n u r)^3 := by
  unfold D M P Q R h
  ring

theorem transfer (n p q t d : ℤ) (he : 4*n*d^3 = p*(p^2-q^2)+4*t^3) :
    (X p q)^3+(Y p q)^3+(Z p q t)^3 = n*(Z p q d)^3 := by
  unfold X Y Z H
  linear_combination -54*(3*p^2+q^2)^3 * he

theorem chart (n u r : ℤ) :
    (X (P n u r) (Q n u r))^3 + (Y (P n u r) (Q n u r))^3 +
      (Z (P n u r) (Q n u r) (R n u r))^3 =
      n*(Z (P n u r) (Q n u r) (D n u r))^3 :=
  transfer _ _ _ _ _ (level n u r)

theorem M_expand (n u r : ℤ) :
    M n u r = (n+r^3)*(n+4*r^3) - 2*(n-2*r^3)*u^3 + u^6 := by
  unfold M h
  ring

theorem Q_expand (n u r : ℤ) :
    Q n u r = 2*(n+r^3)^2*(n-8*r^3) + u^3*(-6*(n-2*r^3)^2-27*n*r^3)
     + 6*u^6*(n-2*r^3) - 2*u^9 := by
  unfold Q h
  ring

def avoid (n u : ℤ) := u*M n u 1*H (P n u 1) (Q n u 1)

theorem small5 : ∀ n : Fin 5, avoid n.val 1 % 5 ≠ 0 := by decide +kernel
theorem small7 : ∀ n : Fin 7, n.val ≠ 2 →
    avoid n.val 1 % 7 ≠ 0 ∨ avoid n.val 3 % 7 ≠ 0 := by decide +kernel
theorem small11 : ∀ n : Fin 11, avoid n.val 1 % 11 ≠ 0 := by decide +kernel
theorem small13 : ∀ n : Fin 13, avoid n.val 1 % 13 ≠ 0 ∨
    avoid n.val 2 % 13 ≠ 0 := by decide +kernel
theorem small17 : ∀ n : Fin 17, avoid n.val 1 % 17 ≠ 0 := by decide +kernel
theorem small19 : ∀ n : Fin 19, avoid n.val 1 % 19 ≠ 0 ∨
    avoid n.val 2 % 19 ≠ 0 := by decide +kernel
theorem small23 : ∀ n : Fin 23, avoid n.val 1 % 23 ≠ 0 := by decide +kernel

#print axioms level
#print axioms transfer
#print axioms chart
#print axioms M_expand
#print axioms Q_expand
#print axioms small5
#print axioms small7
#print axioms small11
#print axioms small13
#print axioms small17
#print axioms small19
#print axioms small23

end ThreeCubesResearch.AGI.SplitChart

namespace ThreeCubesResearch.AGI.SplitChart

theorem caseThree (k u r s : ℤ) (he : h (3*k) u r = 9*s) :
    D (3*k) u r = 81*(u*r*(3*s^2+k*r^3)) ∧
    P (3*k) u r = 81*(-k*u^3*r^3) ∧
    Q (3*k) u r = 81*(3*(6*s^3-k*r^3*(k-3*s))) ∧
    R (3*k) u r = 81*(k*u*r^2*(3*s+r^3)) := by
  unfold D M P Q R
  rw [he,show u^3+2*r^3=3*k-9*s by unfold h at he; omega]
  constructor; · ring
  constructor; · ring
  constructor <;> ring

theorem caseTwo (n u r s : ℤ) (he : h n u r = 3*s) :
    D n u r = 27*(u*r*(s^2+n*r^3)) ∧
    P n u r = 27*(-n*u^3*r^3) ∧
    Q n u r = 27*(2*s^3-n*r^3*(n-3*s)) ∧
    R n u r = 27*(n*u*r^2*(s+r^3)) := by
  unfold D M P Q R
  rw [he,show u^3+2*r^3=n-3*s by unfold h at he; omega]
  constructor; · ring
  constructor; · ring
  constructor <;> ring

theorem caseOne (s v r : ℤ) :
    D (9*s-r^3) (3*v) r = 243*(v*r*(27*v^6+6*v^3*r^3-18*v^3*s+r^3*s+3*s^2)) ∧
    P (9*s-r^3) (3*v) r = 243*(3*v^3*r^3*(r^3-9*s)) ∧
    Q (9*s-r^3) (3*v) r = 243*(-3*(54*v^9+18*v^6*r^3-54*v^6*s+
        v^3*r^6-3*v^3*r^3*s+18*v^3*s^2+2*r^3*s^2-2*s^3)) ∧
    R (9*s-r^3) (3*v) r = 243*((9*s-r^3)*v*r^2*(s-3*v^3)) := by
  unfold D M P Q R h
  constructor; · ring
  constructor; · ring
  constructor <;> ring

theorem clearedMultiple (p q t : ℤ) :
    X p (3*q) = 9*(p*(p^2-9*q^2)+3*q*(p^2-q^2)) ∧
    Y p (3*q) = 9*(p*(p^2-9*q^2)-3*q*(p^2-q^2)) ∧
    Z p (3*q) t = 9*(2*t*(p^2+3*q^2)) := by
  unfold X Y Z H
  constructor; · ring
  constructor <;> ring

theorem clearedOne (p q t : ℤ) :
    X (3*p) (3*q) = 27*X p q ∧
    Y (3*p) (3*q) = 27*Y p q ∧
    Z (3*p) (3*q) t = 27*(2*t*H p q) := by
  unfold X Y Z H
  constructor; · ring
  constructor <;> ring

theorem richmond (w r : ℤ) :
    (r*(3*w-1-w^3))^3+(r*(3*w*(1-w)))^3+(r*(w^3+1))^3 =
      9*r^3*w*(w^2-w+1)^3 := by
  ring

#print axioms caseThree
#print axioms caseTwo
#print axioms caseOne
#print axioms clearedMultiple
#print axioms clearedOne
#print axioms richmond
end ThreeCubesResearch.AGI.SplitChart
