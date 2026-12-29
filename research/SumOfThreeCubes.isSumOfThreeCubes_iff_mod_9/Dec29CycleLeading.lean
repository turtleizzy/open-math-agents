import Dec29CycleTests

/-! First two residue calculations for the coefficient matrix at three. -/
namespace ThreeCubesResearch.CycleGrid

open CubicPath EisensteinResidual FixedGrid NormGrid QuadraticAlgebra

def det (X Y Z : Vec ℤ) := X.r*(Y.s*Z.t-Y.t*Z.s) +
  Y.r*(Z.s*X.t-Z.t*X.s) + Z.r*(X.s*Y.t-X.t*Y.s)

section
variable (k p x y z b i j t e w : ℤ)

set_option maxHeartbeats 1700000 in
theorem base_mod :
    9 ∣ (cycle (3*k) ⟨p+3*x,b+3*i,t⟩ ⟨p+3*y,b+3*j,t+e⟩ ⟨p+3*z,b,t-e+3*w⟩).r-3*p^3 := by
  refine ⟨b^3*k + 3*b^2*i*k + 3*b^2*j*k + 3*b*i^2*k + 6*b*i*j*k + 3*b*j^2*k - 3*b*k*p*t - 3*b*k*p*w
    - 3*b*k*t*x - 3*b*k*t*y - 3*b*k*t*z - 3*b*k*w*x - 3*b*k*w*y - 3*b*k*w*z - e^3*k^2
    + 3*e^2*k^2*w - 3*e*i*k*x + 3*e*i*k*z + 3*e*j*k*y - 3*e*j*k*z + 9*i^2*j*k - 3*i*k*p*t
    - 3*i*k*p*w - 3*i*k*t*x - 3*i*k*t*y - 3*i*k*t*z - 9*i*k*w*z - 3*j*k*p*t - 3*j*k*p*w
    - 3*j*k*t*x - 3*j*k*t*y - 3*j*k*t*z - 9*j*k*w*y + 3*k^2*t^3 + 9*k^2*t^2*w
    + 9*k^2*t*w^2 + p^2*x + p^2*y + p^2*z + p*x^2 + 2*p*x*y + 2*p*x*z + p*y^2 + 2*p*y*z
    + p*z^2 + 3*x^2*y + 3*x*z^2 + 3*y^2*z,?_⟩
  simp only [cycle,plus,mul,adj]
  ring

set_option maxHeartbeats 1600000 in
theorem r_mod :
    27 ∣ (cycle (3*k) ⟨3*x,b+3*i,t⟩ ⟨3*y,b+3*j,t+e⟩ ⟨3*z,b,t-e+3*w⟩).r-
      9*(k*b^3-k^2*e^3) := by
  refine ⟨b^2*i*k + b^2*j*k + b*i^2*k + 2*b*i*j*k + b*j^2*k - b*k*t*x - b*k*t*y - b*k*t*z - b*k*w*x
    - b*k*w*y - b*k*w*z + e^2*k^2*w - e*i*k*x + e*i*k*z + e*j*k*y - e*j*k*z + 3*i^2*j*k
    - i*k*t*x - i*k*t*y - i*k*t*z - 3*i*k*w*z - j*k*t*x - j*k*t*y - j*k*t*z - 3*j*k*w*y
    + k^2*t^3 + 3*k^2*t^2*w + 3*k^2*t*w^2 + x^2*y + x*z^2 + y^2*z,?_⟩
  simp only [cycle,plus,mul,adj]
  ring

set_option maxHeartbeats 1600000 in
theorem s_mod :
    27 ∣ (cycle (3*k) ⟨3*x,b+3*i,t⟩ ⟨3*y,b+3*j,t+e⟩ ⟨3*z,b,t-e+3*w⟩).s-
      9*(b*(x+y+z)^2+k*e^2*(x+y+z)) := by
  refine ⟨b*e*i*k - b*e*j*k - b*i*k*w + 2*b*j*k*w - b*x*y - b*x*z - b*y*z + e*i^2*k - e*j^2*k
    - e*k*t*x + e*k*t*z - 2*e*k*w*x - e*k*w*y + i^2*k*t - i*j*k*t - i*x*y + i*z^2
    + j^2*k*t + 3*j^2*k*w + j*x^2 - j*y*z + 2*k*t*w*x - k*t*w*y - k*t*w*z + 3*k*w^2*x,?_⟩
  simp only [cycle,plus,mul,adj]
  ring

theorem det_mod :
    9 ∣ det ⟨3*x,b+3*i,t⟩ ⟨3*y,b+3*j,t+e⟩ ⟨3*z,b,t-e+3*w⟩-3*b*e*(x+y+z) := by
  refine ⟨-b*e*x + b*w*x - b*w*y + e*i*y + e*i*z - e*j*x - i*t*y + i*t*z - 3*i*w*y + j*t*x - j*t*z
    + 3*j*w*x,?_⟩
  simp only [det]
  ring

end

#print axioms base_mod
#print axioms r_mod
#print axioms s_mod
#print axioms det_mod

end ThreeCubesResearch.CycleGrid
