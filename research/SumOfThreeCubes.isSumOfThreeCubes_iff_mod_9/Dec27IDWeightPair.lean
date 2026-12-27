import Dec27IDWeightTest
import Dec27CyWeights

/-! The absolute norm as a product of six determinants. -/
namespace ThreeCubesResearch.IDWeight
open CycleMatrix ThreeFactors NormGrid
noncomputable section

variable {θ ω u v x y : ℂ} {n a b k : ℤ} {A B C : Vec ℤ}

private theorem prod (hω : ω^2+ω+1=0) (x y z : ℂ) :
    (x+y+z)*(x+y*ω+z*ω^2)*(x+y*ω^2+z*ω)=x^3+y^3+z^3-3*x*y*z := by
  rw [show ω^2= -ω-1 by linear_combination hω]
  linear_combination -(x+y+z)*(y-z)^2*hω

def lin (ω u v : ℂ) := linear (-1) u v ω/3

theorem dual (hω : ω^2+ω+1=0) (hs : 3*(-1:ℂ)+u+v=6) (hp : (-1:ℂ)*u*v=3) :
    lin ω u v+lin ω v u= -5 ∧ lin ω u v*lin ω v u=14 := by
  unfold lin linear
  rw [show ω^2= -ω-1 by linear_combination hω]
  constructor
  · linear_combination -hs/3
  · linear_combination ((12+u+v)*hs+3*hp-(u-v)^2*hω)/9

theorem dual_cubes (hs : x+y= -5) (hp : x*y=14) :
    x^3+y^3=85 ∧ (x^3-y^3)^2= -3751 := by
  have he : x^3+y^3=85 := by
    linear_combination ((x+y)^2-5*(x+y)+25-42)*hs - 3*(x+y)*hp
  exact ⟨he,by linear_combination (x^3+y^3+85)*he - 4*((x*y)^2+14*x*y+196)*hp⟩

def factor (x y θ : ℂ) (k : ℤ) (B C : ℚ) := (C:ℂ)+k*x*θ+B*y*θ^2
def part (x y n k B C : ℂ) := C^3+n*k^3*x^3+n^2*B^3*y^3-42*n*C*k*B

theorem cubic (hθ : θ^3=n) (hω : ω^2+ω+1=0) (hp : x*y=14)
    (k : ℤ) (B C : ℚ) :
    factor x y θ k B C * factor x y (θ*ω) k B C * factor x y (θ*ω^2) k B C =
      part x y n k B C := by
  unfold factor part
  rw [mul_pow θ ω 2,mul_pow θ (ω^2) 2,fourth hω]
  simp only [← mul_assoc]
  rw [prod hω,mul_pow (↑k*x) θ 3,mul_pow (↑B*y) (θ^2) 3,←pow_mul,
    show 2*3=3*2 by decide,pow_mul,hθ]
  linear_combination -3*(C:ℂ)*k*B*θ^3*hp-42*(C:ℂ)*k*B*hθ

theorem paired (hs : x+y= -5) (hp : x*y=14) (n k : ℤ) (B C : ℚ) :
    4*part x y n k B C*part y x n k B C = ↑(scalar n k B C) := by
  obtain ⟨h1,h2⟩ := dual_cubes hs hp
  let e := part x y n k B C
  let f := part y x n k B C
  have hsum : e+f=↑(realPart n k B C) := by
    dsimp [e,f,part,realPart]
    push_cast
    linear_combination ((n:ℂ)*k^3+(n:ℂ)^2*B^3)*h1
  have hdiff : e-f=(x^3-y^3)*n*((k:ℂ)^3-n*B^3) := by dsimp [e,f,part];ring
  calc
    _ = (e+f)^2-(e-f)^2 := by change 4*e*f=_;ring
    _ = _ := by
      rw [hsum,hdiff,mul_pow,mul_pow,h2]
      unfold scalar;push_cast;ring

#print axioms dual
#print axioms cubic
#print axioms paired

end
end ThreeCubesResearch.IDWeight
