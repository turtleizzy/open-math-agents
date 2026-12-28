import Mathlib

/-! Negative Pell equations and triples with affine level. -/
namespace ThreeCubesResearch.IDBitangent

def f (X : ℤ) := X^2-9*X+19
def g (X : ℤ) := 5-(X-3)^2

theorem sextic (X : ℤ) :
    (X^2+1)*f X^2+g X^3=297-54*X := by unfold f g; ring

theorem base {X Y : ℤ} (hp : X^2+1=2*Y^2) :
    (1+3*Y*f X)^3+(1-3*Y*f X)^3+(3*g X)^3=8021-1458*X := by
  linear_combination 27*sextic X - 27*f X^2*hp

theorem scale {X Y s : ℤ} (hp : X^2+1=s*Y^2) (k : ℤ) :
    (k*s+6*k*Y*f X)^3+(k*s-6*k*Y*f X)^3+(6*k*g X)^3=
      2*k^3*(s^3+32076-5832*X) := by
  linear_combination 216*k^3*sextic X - 216*k^3*f X^2*hp

def C (h k y : ℤ) := 2*h^3+8019*k^3*y^6
def L (k y : ℤ) := 1458*k^3*y^6

theorem transfer {X V D k y h : ℤ} (hp : X^2+1=D*V^2) (hh : 2*h=k*D) :
    (h+3*k*y^3*V*f X)^3+(h-3*k*y^3*V*f X)^3+(3*k*y^2*g X)^3=
      C h k y-L k y*X := by
  unfold C L
  linear_combination 27*k^3*y^6*sextic X +
      27*k^2*y^6*f X^2*(V^2*hh-k*hp)

theorem bound {X V D k y h : ℤ} (hp : X^2+1=D*V^2)
    (hd : 0<D) (hv : 0<V) (hk : 0<k) (hy : 0<y) (hx : 18≤|X|) :
    |C h k y-L k y*X|^3 ≤ (|C h k y|+L k y)^3*D*(6*k*y^3*V*f X) := by
  have hl : 0<L k y := by unfold L; positivity
  have hf : X^2 ≤ 2*f X := by
    unfold f
    rcases le_or_gt 0 X with h|h
    · rw [abs_of_nonneg h] at hx
      nlinarith
    nlinarith
  have hh : |C h k y-L k y*X| ≤ (|C h k y|+L k y)*|X| := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_pos hl,add_mul]
    nlinarith only [hx,abs_nonneg (C h k y)]
  have hxv : |X|≤D*V := by
    have h₂ : X^2 ≤ (D*V)^2 := by
      nlinarith [mul_nonneg (show 0≤D^2-D by nlinarith) (sq_nonneg V)]
    nlinarith [sq_abs X,show 0<D*V by positivity]
  have hf' : X^2 ≤ 6*k*y^3*f X := by
    have h₁ : (2:ℤ)≤6*k*y^3 := by
      have h : 0<k*y^3 := by positivity
      linarith
    nlinarith [mul_le_mul_of_nonneg_right h₁ (show 0≤f X by nlinarith)]
  have h₃ : |X|^3 ≤ D*(6*k*y^3*V*f X) := by
    calc
      |X|^3 = |X| * X^2 := by rw [pow_succ',sq_abs]
      _ ≤ (D*V)*(6*k*y^3*f X) := by gcongr
      _ = D*(6*k*y^3*V*f X) := by ring
  calc
    _ ≤ ((|C h k y|+L k y)*|X|)^3 := by gcongr
    _ = (|C h k y|+L k y)^3*|X|^3 := by ring
    _ ≤ (|C h k y|+L k y)^3*(D*(6*k*y^3*V*f X)) := by gcongr
    _ = _ := by ring

#print axioms sextic
#print axioms base
#print axioms scale
#print axioms transfer
#print axioms bound
end ThreeCubesResearch.IDBitangent
