import Dec30QCKitRaw

/-! The integral secant formulas, retaining their common factor at the gradient. -/
namespace ThreeCubesResearch.QC

namespace Kit
open Stride FX.Mesh

structure Branch (n c : ℤ) where
  A : Vec
  B : Vec
  D : ℤ
  U : ℤ
  s : ℤ
  E : ℤ
  C : ℤ
  V : ℤ
  ns : s ≠ 0
  nu : U ≠ 0
  first : cube A = n*D^3
  second : cube B = n*U^3*c
  left : polar A B = s*E
  right : polar B A = s*C
  step : U = s*V
  rank : disc (raw A B n D (polar A B) (polar B A) U c) ≠ 0

namespace Branch

variable {n c : ℤ} (b : Branch n c)

def R : Rows := dilate b.U (raw b.A b.B n b.D (polar b.A b.B) (polar b.B b.A) b.U c)
def alpha (t : ℤ) := b.E - n*b.D*b.V*b.U*t^2
def beta (t : ℤ) := b.C - n*b.D^2*b.V*t
def X (t : ℤ) : Vec := fun i => b.alpha t*b.A i - b.beta t*b.B i
def W (t : ℤ) := b.D*b.E - b.U*b.C*t
def delta := (b.D*b.E)^3 - c*(b.U*b.C)^3

theorem disc_ne : disc b.R ≠ 0 := by
  rw [R,disc_dilate]
  exact mul_ne_zero (pow_ne_zero _ b.nu) b.rank

theorem alpha_mul (t : ℤ) :
    b.s * b.alpha t = polar b.A b.B - n*b.D*(b.U*t)^2 := by
  rw [b.left,b.step,alpha,b.step]
  ring

theorem beta_mul (t : ℤ) :
    b.s * b.beta t = polar b.B b.A - n*b.D^2*(b.U*t) := by
  rw [b.right,b.step,beta]
  ring

theorem W_eq (t : ℤ) : b.W t = b.alpha t * b.D - b.beta t*(b.U*t) := by
  unfold W alpha beta
  ring

theorem X_eq (t : ℤ) (i : Fin 3) :
    b.s*b.X t i = val (sec (b.A i) (b.B i) n b.D
      (polar b.A b.B) (polar b.B b.A)) (b.U*t) := by
  rw [X,mul_sub,← mul_assoc,←mul_assoc,b.alpha_mul,b.beta_mul]
  simp [val,sec]
  ring

theorem cube_eq (t : ℤ) :
    cube (b.X t)-n*b.W t^3 = (b.beta t)^3*n*b.U^3*(t^3-c) := by
  have m : b.beta t*(polar b.A b.B - n*b.D*(b.U*t)^2) -
      b.alpha t*(polar b.B b.A - n*b.D^2*(b.U*t)) = 0 := by
    rw [←b.alpha_mul,←b.beta_mul]
    ring
  have a := b.first
  have d := b.second
  rw [b.W_eq]
  unfold cube polar at *
  unfold X
  linear_combination (b.alpha t)^3*a - (b.beta t)^3*d + 3*b.alpha t*b.beta t*m

theorem track {q : ℕ} {t : ℤ} {x : Vec} (h : (q:ℤ) ∣ t^3-c)
    (e : ∀ i, (q:ℤ) ∣ b.X t i - b.W t*x i) :
    Tracks b.R b.s (b.W t) q t x := by
  intro i
  rw [R,eval_dilate]
  have a := eval_sq (sec (b.A i) (b.B i) n b.D
    (polar b.A b.B) (polar b.B b.A)) b.U h
  rw [←b.X_eq] at a
  rw [←Int.modEq_iff_dvd]
  refine Int.ModEq.trans ?_ (Int.modEq_iff_dvd.mpr a)
  rw [Int.modEq_iff_dvd]
  rw [show (b.s*b.X t i)^2 - (b.s*b.W t)^2*x i^2 =
    b.s^2*(b.X t i+b.W t*x i)*(b.X t i - b.W t*x i) by ring]
  exact dvd_mul_of_dvd_right (e i) _

#print axioms cube_eq
#print axioms track
end Branch

end Kit

end ThreeCubesResearch.QC
