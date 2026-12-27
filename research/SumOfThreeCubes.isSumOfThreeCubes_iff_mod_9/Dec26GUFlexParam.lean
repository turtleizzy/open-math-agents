import Dec26GUFlexPrimitive
import CubicGapPell

/-! A parameterized conic direction with a rational linear factor
of the residual cubic. -/
namespace ThreeCubesResearch.GUFlex.Moving

def P (a : ℤ) := 12*a^2*(a-3)*(a+1)
def c (a : ℤ) := a^4-6*a^3+6*a^2+18*a+9
def b (a : ℤ) := (a^2+3)*c a
def B (a : ℤ) := 2*P a+(a^3-3*a^2-9*a-9)*(a^3-3*a^2+3*a+3)
def e (a : ℤ) := 4*a*(a-3)*(a+1)
def f (a : ℤ) := a^4-2*a^3-6*a-9
def V (a z w : ℤ) := e a*z^2+f a*z*w+c a*w^2
def K (a z w : ℤ) := 4*a*z-(a^2+3)*w
def D (a : ℤ) := f a^2-4*e a*c a

theorem conic (a : ℤ) : P a^2+P a*(B a-2*P a)+(B a-2*P a)^2=b a^2 := by
  unfold B b c P
  ring

theorem cubic (a z w : ℤ) :
    4*P a*z^3-3*(B a*z+b a*w)*w^2=3*K a z w*V a z w := by
  unfold B b P K V e f c
  ring

theorem discriminant (a : ℤ) :
    D a=(a-3)*(a+1)*(a^2-6*a-3)^3 := by
  unfold D e f c
  ring

theorem axes (a : ℤ) :
    V a (a^2+3) (4*a)=8*a*(a^2-3)^3 ∧
    V a (b a) (-B a)=16*a^2*c a^3 ∧
    B a*(a^2+3)+4*a*b a=(a-3)*(a+1)*(a^2+3)^3 := by
  unfold V e f B b c P
  constructor
  · ring
  constructor <;> ring

variable {a : ℤ}

theorem coeff_pos (ha : a≤ -4) : 0<P a ∧ 0<c a := by
  have ne : a≠0 := by omega
  have na : 0<a^2 := by positivity
  constructor
  · rw [P,mul_assoc]
    exact mul_pos (by positivity) (mul_pos_of_neg_of_neg (by omega) (by omega))
  · have ns := mul_neg_of_pos_of_neg na (show a<0 by omega)
    have he := mul_pos_of_neg_of_neg (show a<0 by omega) (show a+3<0 by omega)
    unfold c
    nlinarith only [ns,he,show 0≤a^4 by positivity]

theorem signs (ha : a≤ -4) :
    V a (a^2+3) (4*a)<0 ∧ 0<V a (b a) (-B a) ∧
    0<B a*(a^2+3)+4*a*b a := by
  obtain ⟨h1,h2,h3⟩ := axes a
  have pos := (coeff_pos ha).2
  have ne : a≠0 := by omega
  have e1 : 0<a^2-3 := by nlinarith
  have e2 : 0<(a-3)*(a+1) := mul_pos_of_neg_of_neg (by omega) (by omega)
  rw [h1,h2,h3]
  exact ⟨mul_neg_of_neg_of_pos (by omega) (by positivity),by positivity,by positivity⟩


theorem radicand (ha : a≤ -4) : 0<D a ∧ ¬IsSquare (D a) := by
  have he : 0<a^2-6*a-3 := by nlinarith
  have e1 : 0<(a-3)*(a+1) := mul_pos_of_neg_of_neg (by omega) (by omega)
  rw [discriminant]
  refine ⟨by positivity,?_⟩
  rw [show (a-3)*(a+1)*(a^2-6*a-3)^3=
      ((a-3)*(a+1)*(a^2-6*a-3))*(a^2-6*a-3)^2 by ring]
  apply CubicGapPell.nonsquare_mul_square _ he.ne'
  rintro ⟨z,hz⟩
  have h : (a^2-4*a-5)^2< |z|^2 ∧ |z|^2<(a^2-4*a-4)^2 := by
    rw [sq_abs,sq z,←hz]
    constructor <;> nlinarith
  have lo : a^2-4*a-5 < |z| := by
    by_contra! ge
    exact h.1.not_ge (pow_le_pow_left₀ (abs_nonneg _) ge 2)
  have hi : |z| < a^2-4*a-4 := by
    by_contra! ge
    exact h.2.not_ge (pow_le_pow_left₀ (by nlinarith) ge 2)
  omega

#print axioms cubic
#print axioms signs
#print axioms radicand
end ThreeCubesResearch.GUFlex.Moving
