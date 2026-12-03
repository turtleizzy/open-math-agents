import DyadicDoubleSupport

/-! A second integer coordinate on the same target can clear a denominator
which is inescapable on a rank-one first fiber. -/
namespace ThreeCubesResearch.InertCubeClassCoordinateChange

def firstZ (T b : ℤ) := 3*b^2+1-T^2+6*T*b
def lastZ (T b : ℤ) := 3*b^2+1-T^2-6*T*b
def firstScale (T b : ℤ) := 1-T^2-3*b^2-6*b
def lastScale (T b : ℤ) := 1-T^2-3*b^2+6*b

theorem equal_targets (T b : ℤ) :
    firstZ T b ^ 3 + T * firstScale T b ^ 3 = lastZ T b ^ 3 + T * lastScale T b ^ 3 := by
  unfold firstZ firstScale lastZ lastScale; ring

theorem transfer {m n z w D u a b : ℤ}
    (seed : a^3+b^3=m*D^3) (first : n=z^3+m)
    (change : z^3+m=w^3+m*(D*u)^3) : n=(u*a)^3+(u*b)^3+w^3 := by
  linear_combination first+change-u^3*seed

theorem same_target_example :
    ((-41:ℤ)^3+166^3=5^3*36043) ∧
    (6612949176:ℤ)=1877^3+36043 ∧ (6612949176:ℤ)=851^3+36043*55^3 ∧
    (6612949176:ℤ)=(-451)^3+1826^3+851^3 ∧ (6612949176:ℤ)%9=6 := by norm_num

def Z (j : ℤ) := 225*j^2+8650230*j-27715817500
def W (j : ℤ) := 225*j^2-8650410*j-27712357372
def V (j : ℤ) := -450*j^2+120*j-55428174896
def U (j : ℤ) := -450*j^2+240*j-55428174920

theorem scaled_sections (j : ℤ) :
    firstZ 288344 (15*j-3)=3*Z j ∧ lastZ 288344 (15*j-3)=3*W j ∧
    2*firstScale 288344 (15*j-3)=3*V j ∧ 2*lastScale 288344 (15*j-3)=3*U j := by
  unfold firstZ lastZ firstScale lastScale Z W V U
  refine ⟨?_,?_,?_,?_⟩ <;> ring

theorem hard_family (j : ℤ) :
    Z j ^3+36043*V j ^3=W j ^3+36043*U j ^3 ∧
    V j %5=4 ∧ U j %5=0 ∧ (Z j ^3+36043*V j ^3)%9=6 := by
  unfold Z V U W
  constructor
  · ring
  constructor
  · omega
  constructor
  · omega
  · ring_nf; omega

end ThreeCubesResearch.InertCubeClassCoordinateChange
#print axioms ThreeCubesResearch.InertCubeClassCoordinateChange.equal_targets
#print axioms ThreeCubesResearch.InertCubeClassCoordinateChange.transfer
#print axioms ThreeCubesResearch.InertCubeClassCoordinateChange.same_target_example
#print axioms ThreeCubesResearch.InertCubeClassCoordinateChange.scaled_sections
#print axioms ThreeCubesResearch.InertCubeClassCoordinateChange.hard_family
