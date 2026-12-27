import Mathlib

/-! A family of rational sections through the difficult three-adic classes. -/

namespace ThreeCubesResearch.ID.Sextic

section Identity
variable {A : Type*} [CommRing A]

def level (v h : A) := (v + 1)^3 + 3*v*h - 2
def aux (h : A) := h^2 + h + 1
def ratio (v h : A) := h * aux h - v * ((v + 1)^2 + 2*h)
def den (v h : A) := (v*h + v + 1) * ratio v h + 3*v * aux h
def X (v h : A) :=
  (h^3*v + 2*h^2*v - 3*h^2 - 4*h*v^2 - 3*h*v - 3*h -
    v^4 - 4*v^3 - 6*v^2 - 3) * ratio v h +
  3*v * (-h^2*v - h^2 - h*v^2 + 3*h*v - 2*h + 2*v^3 + 4*v^2 + 2*v - 3)
def Y (v h : A) := 9*v * level v h - X v h
def Z (v h : A) := 3 * level v h * ratio v h
def D (v h : A) := 3 * den v h

theorem pair (v h : A) : X v h + Y v h = 9*v * level v h := by
  unfold Y
  ring

set_option maxHeartbeats 2400000 in
theorem square (v h : A) :
    (den v h)^3 =
      (level v h)^2 * (ratio v h)^3 + v * ((X v h)^2 -
        9*v*level v h*X v h + 27*v^2*(level v h)^2) := by
  unfold den X ratio level aux
  ring

theorem identity (v h : A) :
    (X v h)^3 + (Y v h)^3 + (Z v h)^3 = level v h * (D v h)^3 := by
  unfold Y Z D
  rw [mul_pow (3 : A) (den v h), square]
  ring

end Identity

def sectionAt (v n : ℚ) := (n + 2 - (v + 1)^3)/(3*v)

theorem specializes (v n : ℚ) (hv : v ≠ 0) :
    let h := sectionAt v n
    (X v h)^3 + (Y v h)^3 + (Z v h)^3 = n * (D v h)^3 ∧
      X v h + Y v h = 9*v*n := by
  have e : level v (sectionAt v n) = n := by
    unfold level sectionAt
    field_simp
    ring
  simp only [identity,pair,e,and_self]

theorem sectionSeed :
    (sectionAt (-1) 1, sectionAt (-1) (-2), sectionAt (-2) 3,
      sectionAt (-5) (-6), sectionAt 1 12) = (-1,0,-1,-4,2) := by
  norm_num [sectionAt]

theorem seedPoints :
    let P := fun (v h : ℚ) => (X v h / D v h, Y v h / D v h, Z v h / D v h)
    P (-1) (-1) = (-(1/2),1,1/2) ∧
    P (-1) 0 = (-1,-1,0) ∧
    P (-2) (-1) = (1,1,1) ∧
    P (-5) (-4) = (121/43,-131/43,-8/43) ∧
    P 1 2 = (-7/5,11/5,8/5) := by
  norm_num [X,Y,Z,D,den,ratio,level,aux]

#print axioms square
#print axioms identity
#print axioms specializes
#print axioms seedPoints

end ThreeCubesResearch.ID.Sextic
