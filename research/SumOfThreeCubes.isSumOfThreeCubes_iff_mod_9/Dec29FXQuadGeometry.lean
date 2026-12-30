import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! A positive rational quartic with a double zero in each of the six directions.
    Use A = 4Y-X, B = 2X, C = 2Z in the notation for the four lines. -/

namespace ThreeCubesResearch.FX.Quad
variable {R : Type*} [CommRing R] {D q A B C : R}

def plus (D A B C : R) : R := 3*A^2+3*D*B^2+(4*D+9)*C^2
def minus (A B C : R) : R := 6*A*B-12*C^2

def quartic (D A B C : R) : R := plus D A B C ^ 2-D*minus A B C ^ 2

theorem two_lines (r A B C : R) :
    plus (r^2) A B C + r*minus A B C =
    3*(A+r*B)^2+(2*r-3)^2*C^2 := by
  unfold plus minus
  ring

theorem factor (r A B C : R) :
    quartic (r^2) A B C =
    (3*(A+r*B)^2+(2*r-3)^2*C^2)*(3*(A-r*B)^2+(2*r+3)^2*C^2) := by
  unfold quartic plus minus
  ring

theorem pair (hp : q ∣ plus D A B C) (hm : q ∣ minus A B C) :
    q^2 ∣ quartic D A B C := by
  exact dvd_sub (pow_dvd_pow_of_dvd hp 2) (dvd_mul_of_dvd_right
    (pow_dvd_pow_of_dvd hm 2) D)

theorem real_pair (he : q ∣ A^2-D*B^2) (hc : q ∣ C) :
    q^2 ∣ quartic D A B C := by
  have key : quartic D A B C = 9*(A^2-D*B^2)^2 + C^2 *
      ((4*D+9)*(6*A^2+6*D*B^2+(4*D+9)*C^2) + D*(144*A*B-144*C^2)) := by
    unfold quartic plus minus
    ring
  rw [key]
  exact dvd_add (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd he 2) _)
    (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hc 2) _)

theorem eis_pair (he : q ∣ 2*A+3*B) (hf : q ∣ 4*C^2+3*B^2) :
    q^2 ∣ 16*quartic D A B C := by
  have hp : q ∣ 4*plus D A B C := by
    rw [show 4*plus D A B C = 3*(2*A-3*B)*(2*A+3*B)+(4*D+9)*(4*C^2+3*B^2)
      by unfold plus; ring]
    exact dvd_add (dvd_mul_of_dvd_right he _) (dvd_mul_of_dvd_right hf _)
  have hm : q ∣ minus A B C := by
    rw [show minus A B C = 3*B*(2*A+3*B)-3*(4*C^2+3*B^2)
      by unfold minus; ring]
    exact dvd_sub (dvd_mul_of_dvd_right he _) (dvd_mul_of_dvd_right hf _)
  rw [show 16*quartic D A B C = (4*plus D A B C)^2-16*D*minus A B C^2
    by unfold quartic; ring]
  exact dvd_sub (pow_dvd_pow_of_dvd hp 2)
    (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hm 2) _)

theorem mixed_pair (he : q ∣ 3*A+2*D*B) (hf : q ∣ 3*C^2+D*B^2) :
    q^2 ∣ 9*quartic D A B C := by
  have hp : q ∣ 3*plus D A B C := by
    rw [show 3*plus D A B C = (3*A-2*D*B)*(3*A+2*D*B)+(4*D+9)*(3*C^2+D*B^2)
      by unfold plus; ring]
    exact dvd_add (dvd_mul_of_dvd_right he _) (dvd_mul_of_dvd_right hf _)
  have hm : q ∣ minus A B C := by
    rw [show minus A B C = 2*B*(3*A+2*D*B)-4*(3*C^2+D*B^2)
      by unfold minus; ring]
    exact dvd_sub (dvd_mul_of_dvd_right he _) (dvd_mul_of_dvd_right hf _)
  rw [show 9*quartic D A B C = (3*plus D A B C)^2-9*D*minus A B C^2
    by unfold quartic; ring]
  exact dvd_sub (pow_dvd_pow_of_dvd hp 2)
    (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hm 2) _)

theorem nonzero {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {D A B C : K} (hd : 0 < D) (hn : ∀ s : K, s^2 ≠ D)
    (hv : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0) : quartic D A B C ≠ 0 := by
  have hp : 0 < plus D A B C := by
    unfold plus
    rcases hv with h|h|h <;> positivity
  intro he
  have eq := sub_eq_zero.mp (show plus D A B C^2-D*minus A B C^2 = 0 from he)
  have hm : minus A B C ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by decide : 2 ≠ 0), mul_zero] at eq
    exact (pow_ne_zero 2 hp.ne') eq
  apply hn (plus D A B C / minus A B C)
  rw [div_pow,eq,mul_div_cancel_right₀ _ (pow_ne_zero 2 hm)]

#print axioms two_lines
#print axioms factor
#print axioms pair
#print axioms real_pair
#print axioms eis_pair
#print axioms mixed_pair
#print axioms nonzero
end ThreeCubesResearch.FX.Quad
