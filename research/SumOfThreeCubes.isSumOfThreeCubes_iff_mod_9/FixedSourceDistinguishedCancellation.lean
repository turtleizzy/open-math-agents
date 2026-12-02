import FixedSourceDistinguishedDirection

/-! Exact positive congruence for canceling an old denominator on the
distinguished map when one affine coordinate is integral. -/
namespace ThreeCubesResearch.FixedSourceDistinguishedCancellation
open CubicPath TangentPencil CubicGapExceptionalTangentChart FixedSourceDistinguishedDirection
variable {K : Type*} [CommRing K]

def mult (n W a b c : K) := n*(a+2*b)*(a+2*c)-27*a*b*W
def numerator (n e x y w : K) : Point K :=
  let X := x^3; let Y := y^3; let W := w^3; let Z := e^3*W
  ![x*(Y-Z)*mult n W X Y Z,y*(Z-X)*(n*(Y+2*X)*(Y+2*Z)-27*X*Y*W),
    e*w*(X-Y)*(n*(Z+2*X)*(Z+2*Y)-27*X*Y*W),n*e*(X-Y)*(X-Z)*(Y-Z)]

theorem original (n e x y w : K) (h : x^3+y^3+(e*w)^3=n*e^3) :
    third n (O x y (e*w) e) (dir x y (e*w))=scale (e^3) (numerator n e x y w) := by
  funext i
  dsimp only [third]
  rw [(fields n x y (e*w) e).1,(fields n x y (e*w) e).2,h]
  fin_cases i <;> dsimp [O,dir,scale,numerator,mult] <;> ring

theorem mod_prime_power (n x y w : K) (h : x^3+y^3=0) :
    numerator n 0 x y w =
      ![x^10*(n-27*w^3), y*x^9*(n-27*w^3),0,0] := by
  have H : y^3= -x^3 := by linear_combination h
  funext i; fin_cases i <;> dsimp [numerator,mult] <;> rw [H] <;> ring

theorem canceled (n x y w : K) (h : x^3+y^3=0) (hx : IsUnit x) :
    (∀ i, numerator n 0 x y w i=0) ↔ n=27*w^3 := by
  rw [mod_prime_power n x y w h]
  constructor
  · intro hz
    have eq := hz 0
    change x^10*(n-27*w^3)=0 at eq
    exact sub_eq_zero.mp ((hx.pow 10).mul_right_inj.mp (by simpa using eq : x^10*(n-27*w^3)=x^10*0))
  · intro eq i
    fin_cases i <;> simp [eq]

/-- Conditional on L's one linear congruence, this family supplies
prescribed old denominators at arbitrary powers. -/
theorem witnesses (e L : ℤ) :
    let n := 1+3*L-3*L^2*e^3+L^3*e^6
    1^3+(-1+L*e^3)^3+e^3=n*e^3 ∧
    (e ∣ n-27 ↔ e ∣ 3*L-26) := by
  dsimp only
  constructor
  · ring
  · constructor
    · rintro ⟨a,ha⟩
      refine ⟨a+3*L^2*e^2-L^3*e^5,?_⟩
      linear_combination ha
    · rintro ⟨a,ha⟩
      refine ⟨a-3*L^2*e^2+L^3*e^5,?_⟩
      linear_combination ha

#print axioms original
#print axioms mod_prime_power
#print axioms canceled
#print axioms witnesses
end ThreeCubesResearch.FixedSourceDistinguishedCancellation
