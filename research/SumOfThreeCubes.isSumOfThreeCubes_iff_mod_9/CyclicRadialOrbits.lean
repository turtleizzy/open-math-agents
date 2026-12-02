import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-! The order-three symmetry of a cyclic binary cubic and its effect on
integral lattices. All polynomial identities hold before any local arguments. -/
namespace ThreeCubesResearch.CyclicRadialOrbits

variable {K : Type*} [CommRing K]

def form (a b c d x y : K) := a*x^3+b*x^2*y+c*x*y^2+d*y^3
def disc (a b c d : K) := b^2*c^2-4*a*c^3-4*b^3*d-27*a^2*d^2+18*a*b*c*d
def X (a b c d t x y : K) := (-t-(b*c-9*a*d))*x-2*(c^2-3*b*d)*y
def Y (a b c d t x y : K) := 2*(b^2-3*a*c)*x+(b*c-9*a*d-t)*y

/-- Dividing both output coordinates by `2*t` in the field of fractions
gives the cyclic automorphism for a nonzero discriminant root. -/
theorem invariant {a b c d t : K} (h : t^2=disc a b c d) (x y : K) :
    form a b c d (X a b c d t x y) (Y a b c d t x y) = (2*t)^3*form a b c d x y := by
  unfold X Y form disc at *
  linear_combination (-9*t*(a*x^3+b*x^2*y+c*x*y^2+d*y^3)
    +(27*a^2*d-9*a*b*c+2*b^3)*x^3+(27*a*b*d-18*a*c^2+3*b^2*c)*x^2*y
    +(-27*a*c*d+18*b^2*d-3*b*c^2)*x*y^2+(-27*a*d^2+9*b*c*d-2*c^3)*y^3)*h

theorem order_three {a b c d t : K} (h : t^2=disc a b c d) (x y : K) :
    X a b c d t (X a b c d t x y) (Y a b c d t x y)+(2*t)*X a b c d t x y+(2*t)^2*x=0 ∧
    Y a b c d t (X a b c d t x y) (Y a b c d t x y)+(2*t)*Y a b c d t x y+(2*t)^2*y=0 := by
  unfold X Y disc at *
  constructor
  · linear_combination 3*x*h
  · linear_combination 3*y*h

def cubes (a b c : K) := a^3+b^3+c^3

/-- Smith kernel generator is `m*(a,b,c)`; its next iterate is `(r,s,t)`.
The two orbit identities determine both mixed coefficients. -/
theorem lattice_polynomial {m a b c r s t : K}
    (h₁ : cubes r s t=m^3*cubes a b c)
    (h₂ : cubes (-(m*a+r)) (-(m*b+s)) (-(m*c+t))=m^3*cubes a b c) (x y : K) :
    cubes (x*m*a+y*r) (x*m*b+y*s) (x*m*c+y*t)=
      m^2*(m*cubes a b c*(x^3-3*x*y^2+y^3)+3*(a^2*r+b^2*s+c^2*t)*(x^2*y-x*y^2)) := by
  unfold cubes at *
  linear_combination (y^3-x*y^2)*h₁-x*y^2*h₂

theorem index_sq {m a b c r s t : ℤ}
    (h₁ : cubes r s t=m^3*cubes a b c)
    (h₂ : cubes (-(m*a+r)) (-(m*b+s)) (-(m*c+t))=m^3*cubes a b c) (x y : ℤ) :
    m^2∣cubes (x*m*a+y*r) (x*m*b+y*s) (x*m*c+y*t) :=
  ⟨_,lattice_polynomial h₁ h₂ x y⟩

theorem index_sq_at_three {m a b c r s t : ℤ} (hm : 3∣m)
    (h₁ : cubes r s t=m^3*cubes a b c)
    (h₂ : cubes (-(m*a+r)) (-(m*b+s)) (-(m*c+t))=m^3*cubes a b c) (x y : ℤ) :
    3*m^2∣cubes (x*m*a+y*r) (x*m*b+y*s) (x*m*c+y*t) := by
  obtain ⟨k,hk⟩ := hm
  refine ⟨k*cubes a b c*(x^3-3*x*y^2+y^3)+(a^2*r+b^2*s+c^2*t)*(x^2*y-x*y^2),?_⟩
  rw [lattice_polynomial h₁ h₂,hk]; ring

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 2048 in
/-- A primitive normal orthogonal to two independent even-weight rows is odd
in every coordinate. The third row of an orbit is their negative sum. -/
theorem parity : ∀ h j k x y z a b c : ZMod 2,
    (h≠0 ∨ j≠0 ∨ k≠0) → (x≠0 ∨ y≠0 ∨ z≠0) → (a≠0 ∨ b≠0 ∨ c≠0) →
    (a+x≠0 ∨ b+y≠0 ∨ c+z≠0) → x+y+z=0 → a+b+c=0 →
    h*x+j*y+k*z=0 → h*a+j*b+k*c=0 → h=1 ∧ j=1 ∧ k=1 := by decide +kernel

/-- On the plane `(7,37,39)` its non-permutation symmetry preserves the
saturated integral lattice. The three cubic values are 118. -/
theorem control :
    cubes (5:ℤ) (-2) 1=118 ∧ cubes (87:ℤ) 207 (-212)=118 ∧
    cubes (-92:ℤ) (-205) 211=118 ∧
    (5:ℤ)+(-2)+1 ≠ 87+207-212 ∧ (5:ℤ)+(-2)+1 ≠ -92-205+211 ∧
    (87:ℤ)+207-212 ≠ -92-205+211 := by norm_num [cubes]

/-- In an Eisenstein basis the square root of the discriminant is a
positive definite integral binary quadratic norm. -/
theorem stable_discriminant (a b : K) :
    disc a b (-(3*a+b)) a=(b^2+3*a*b+9*a^2)^2 := by unfold disc; ring

/-- At a prime dividing this norm, the invariant form is proportional to
a single cube whenever `3*a` is invertible. -/
theorem stable_residual_cube (a b x y : K) :
    27*a^2*form a b (-(3*a+b)) a x y = (3*a*x+b*y)^3+
      (b^2+3*a*b+9*a^2)*(-9*a*x*y^2+(3*a-b)*y^3) := by unfold form; ring

def eNorm (x y : K) := x^2+x*y+y^2
def ePair (x y u v : K) := 2*x*u+x*v+y*u+2*y*v

theorem norm_matrix (x y u v : K) :
    4*eNorm x y*eNorm u v-(ePair x y u v)^2=3*(x*v-y*u)^2 := by
  unfold eNorm ePair; ring

/-- `h = (a,b,c)` is the primitive normal, `N` its lattice index, and
`κ*hᵢ` is the norm of the i-th coordinate row in an Eisenstein basis. -/
theorem norm_index_square {a b c d κ N x y u v : ℤ}
    (h₁ : eNorm x y=κ*a) (h₂ : eNorm u v=κ*b)
    (h₃ : κ*(c^3-a^3-b^3)=a*b*ePair x y u v) (h₄ : (x*v-y*u)^2=N^2*c^2)
    (hd : d^2=3*(4*a^3*b^3-(c^3-a^3-b^3)^2)) :
    (κ*d)^2=(3*N*a*b*c)^2 := by
  have g := norm_matrix x y u v
  rw [h₁,h₂,h₄] at g
  calc
    (κ*d)^2 = 3*(4*κ^2*a^3*b^3-(κ*(c^3-a^3-b^3))^2) := by linear_combination κ^2*hd
    _= (3*N*a*b*c)^2 := by rw [h₃]; linear_combination 3*a^2*b^2*g

/-- Vanishing norm is precisely the condition that a nonzero coordinate
row spans an eigenline modulo the prime. -/
theorem cyclic_row_det (x y : K) : x*(-x-y)-y*y = -eNorm x y := by unfold eNorm; ring

/-- The denominator-three plane has this stable-lattice form. -/
def threeForm (x y : ℤ) := form 2093174 (-4493577) (-5357835) 9851412 x y

theorem three_orbit (x y : ℤ) :
    cubes (-111*x+645*y) (528*x-89*y) (-447*x-118*y)=3^3*threeForm x y ∧
    cubes (534*x-957*y) (439*x-1406*y) (-565*x+1577*y)=3^3*threeForm x y ∧
    cubes (-423*x+312*y) (-967*x+1495*y) (1012*x-1459*y)=3^3*threeForm x y := by
  unfold threeForm form cubes; exact ⟨by ring,by ring,by ring⟩

/-- The analogous form on the plane carrying exact denominator 27. -/
def longForm (x y : ℤ) := form 281826 2425215 (-3270693) 281826 x y

theorem long_orbit (x y : ℤ) :
    cubes (2363*x+688*y) (-1968*x+3183*y) (-293*x-3001*y)=27^3*longForm x y ∧
    cubes (-3051*x+2363*y) (-1215*x-1968*y) (3294*x-293*y)=27^3*longForm x y ∧
    cubes (688*x-3051*y) (3183*x-1215*y) (-3001*x+3294*y)=27^3*longForm x y := by
  unfold longForm form cubes; exact ⟨by ring,by ring,by ring⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
/-- Prime cofactors on the two cyclic planes. The listed first and second
coordinate residues exhibit a 3-adic unit in each numerator row. -/
theorem prime_orbits :
    Nat.Prime 5016631 ∧ Nat.Prime 107686807 ∧
    threeForm (-15) (-7)=114*5016631 ∧ longForm 197 (-20)=114*107686807 ∧
    cubes (-2850:ℤ) (-7297) 7531=3^3*(114*5016631) ∧
    cubes (-1311:ℤ) 3257 (-2564)=3^3*(114*5016631) ∧
    cubes (4161:ℤ) 4040 (-4967)=3^3*(114*5016631) ∧
    (¬(3:ℤ)∣(-7297)) ∧ (¬(3:ℤ)∣3257) ∧ (¬(3:ℤ)∣4040) ∧
    cubes (451751:ℤ) (-451356) 2299=27^3*(114*107686807) ∧
    cubes (-648307:ℤ) (-199995) 654778=27^3*(114*107686807) ∧
    cubes (196556:ℤ) 651351 (-657077)=27^3*(114*107686807) ∧
    (¬(3:ℤ)∣451751) ∧ (¬(3:ℤ)∣(-648307)) ∧ (¬(3:ℤ)∣196556) ∧
    cubes (1685:ℤ) (-1615) 44=114*5016631 ∧
    cubes (2588:ℤ) (-1699) (-535)=114*107686807 := by
  refine ⟨by norm_num1,by norm_num1,?_⟩
  norm_num [threeForm,longForm,form,cubes]

#print axioms stable_discriminant
#print axioms stable_residual_cube
#print axioms norm_matrix
#print axioms norm_index_square
#print axioms cyclic_row_det
#print axioms three_orbit
#print axioms long_orbit
#print axioms prime_orbits

#print axioms invariant
#print axioms order_three
#print axioms lattice_polynomial
#print axioms index_sq
#print axioms index_sq_at_three
#print axioms parity
#print axioms control
end ThreeCubesResearch.CyclicRadialOrbits
