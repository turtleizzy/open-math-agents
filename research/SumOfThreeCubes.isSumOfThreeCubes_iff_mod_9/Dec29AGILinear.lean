import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Coefficient calculations for a common linear denominator with linear
numerator pair sum. The degree arguments are in the companion note. -/
namespace ThreeCubesResearch.AGI.Linear
variable {K : Type*} [CommRing K]

theorem deriv {t D V H d v h : K}
    (e : 3*D^2+4*t^2*V^3=H)
    (f : 6*D*d+8*t*V^3+12*t^2*V^2*v=h) :
    t*V*h-(2*V+3*t*v)*H=3*D*(2*t*V*d-(2*V+3*t*v)*D) := by
  linear_combination (2*V+3*t*v)*e-t*V*f

theorem low (t a b : K) :
    (8*t*(t+a)^3+12*b*t*(t+a)+3*b^2)^2-64*t^2*((t+a)^2+b)^3 =
    b^2*(48*a*t^3+(96*a^2+8*b)*t^2+(48*a^3+72*a*b)*t+9*b^2) := by
  ring

theorem no_cube_two (q : ℚ) : q^3 ≠ 2 ∧ q^3 ≠ 2^2 := by
  have h₂ : padicValRat 2 2=1 := by simpa using padicValRat.self (p:=2) (by decide)
  constructor
  · intro h
    have e := congrArg (padicValRat 2) h
    rw [padicValRat.pow,h₂] at e
    omega
  · intro h
    have e := congrArg (padicValRat 2) h
    rw [padicValRat.pow,padicValRat.pow,h₂] at e
    omega

theorem low_impossible {a b k r : ℚ} (hb : b ≠ 0) (hr : 0 < r)
    (h₀ : r*(9*b^2)= -4*k) (h₁ : r*(48*a^3+72*a*b)=12*k)
    (h₂ : r*(96*a^2+8*b)= -12*k-1) (h₃ : r*(48*a)=4*k) : False := by
  have hA : a = -3*b^2/16 := by
    apply mul_left_cancel₀ hr.ne'
    linear_combination h₀/48+h₃/48
  have e : 16*a^3+24*a*b+9*b^2 = 0 := by
    apply mul_left_cancel₀ hr.ne'
    linear_combination h₁/3+h₀
  rw [hA] at e
  have g : (b+4)*(3*b^3-12*b^2+48*b-64)=0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hb)
    linear_combination -256/9*e
  rcases mul_eq_zero.mp g with h | h
  · have hB : b = -4 := by linarith
    rw [hB] at hA
    norm_num at hA
    rw [hA,hB] at h₂
    rw [hB] at h₀
    linarith
  apply (no_cube_two ((4-b)/b)).1
  rw [div_pow]
  apply (div_eq_iff (pow_ne_zero 3 hb)).mpr
  linear_combination -h

theorem high (t A B C : K) :
    (8*t*A^3+12*t*A*B+3*C)^2-64*t^2*(A^2+B)^3 =
    (48*t*A^2+72*t*B)*(A*C-t*B^2)+8*t^2*B^3+9*C^2 := by ring

theorem lead (t a b x y : K) :
    (t^2+a*t+b)*(x^2*t+2*x*y-a*x^2)-t*(x*t+y)^2 =
    (b*x^2-(y-a*x)^2)*t+b*(2*x*y-a*x^2) := by ring

theorem parameters {a b x y r : ℚ} (hx : x ≠ 0)
    (he : b*x^2=(y-a*x)^2) (hr : r=b*(2*x*y-a*x^2))
    (h₅ : 6*r+x^3=0) (h₄ : 4*a*r+x^2*y=0) :
    ∃ u : ℚ, a= -3*u ∧ b=u^2 ∧ x=6*u^3 ∧ y= -12*u^4 := by
  have hy : y=2*a*x/3 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hx)
    linear_combination h₄-2*a/3*h₅
  rw [hy] at he hr
  have hb : b=a^2/9 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hx)
    linear_combination he
  rw [hb] at hr
  have hx' : x= -2*a^3/9 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hx)
    linear_combination h₅-6*hr
  refine ⟨-a/3,by ring,?_,?_,?_⟩
  · rw [hb]
    ring
  · rw [hx']
    ring
  rw [hy,hx']
  ring

theorem high_remainder (t u : K) :
    (48*t*(t^2-3*u*t+u^2)^2+72*t*(6*u^3*t-12*u^4))*(-36*u^9)
      +8*t^2*(6*u^3*t-12*u^4)^3+9*(36*u^6*t-36*u^7)^2 =
      432*u^11*(4*t^3-17*u*t^2+14*u^2*t+27*u^3) := by ring

theorem high_impossible {u r k : ℚ} (hr : r ≠ 0)
    (h₀ : r*(27*u^3)= -4*k) (h₃ : r*4=4*k) : False := by
  apply (no_cube_two (-3*u)).2
  apply mul_left_cancel₀ hr
  linear_combination -h₀-h₃

#print axioms deriv
#print axioms low
#print axioms no_cube_two
#print axioms low_impossible
#print axioms high
#print axioms lead
#print axioms parameters
#print axioms high_remainder
#print axioms high_impossible

end ThreeCubesResearch.AGI.Linear
