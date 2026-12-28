import Dec27GESection
import Mathlib.Tactic.Linarith
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.Order.Ring.Abs

/-! Two distinct cube roots with invertible difference modulo one modulus. -/
namespace ThreeCubesResearch.Dec27GE.Spacing

variable {n M S t h q r : ℤ}

def aux (q r t h : ℤ) := 16*q^2*h^2-3*r^2-12*q*r*t
def gap (n t h : ℤ) := h^6+27*n*t*(t^2+h^2)-27*n^2

theorem factor (hq : 4*q*M = 3*t^2+h^2) (hr : r*M=h^2*t-3*n) :
    aux q r t h * (4*q*t-r) = 3*(r^3+64*q^3*n) := by
  unfold aux
  linear_combination 16*q^2*r*hq - 64*q^3*hr

theorem evaluate (hq : 4*q*M = 3*t^2+h^2) (hr : r*M=h^2*t-3*n) :
    gap n t h = M^2 * aux q r t h := by
  calc
    _ = (3*t^2+h^2)^2*h^2-3*(h^2*t-3*n)^2-3*(3*t^2+h^2)*(h^2*t-3*n)*t := by
      unfold gap
      ring
    _ = _ := by
      rw [← hq, ← hr]
      unfold aux
      ring

theorem quartic (hq : 4*q*M = 3*t^2+h^2) (hr : r*M=h^2*t-3*n) :
    let U := aux q r t h
    16*q^2*U*h^2 = (U+3*r^2)^2 + 576*q^3*n*r := by
  have he := factor hq hr
  dsimp only
  unfold aux at *
  linear_combination 3*r*he

theorem nonzero (hn : ∀ z : ℚ, z^3 ≠ n) (hh : h ≠ 0)
    (hq : 4*q*M = 3*t^2+h^2) (hr : r*M=h^2*t-3*n) :
    aux q r t h ≠ 0 := by
  have q0 : q ≠ 0 := by
    intro eq
    rw [eq] at hq
    nlinarith only [hq, sq_nonneg t, sq_pos_of_ne_zero hh]
  have qr : (q:ℚ) ≠ 0 := by exact_mod_cast q0
  intro he
  have he' := factor hq hr
  rw [he, zero_mul] at he'
  have hrat : (0:ℚ) = 3*((r:ℚ)^3+64*(q:ℚ)^3*(n:ℚ)) := by exact_mod_cast he'
  apply hn (-r/(4*(q:ℚ)))
  field_simp
  linear_combination hrat / 3

theorem bound (hn : ∀ z : ℚ, z^3 ≠ n) (hM : M ≠ 0) (hh : h ≠ 0)
    (hc : IsCoprime M h)
    (hS : M ∣ S^3-n) (hT : M ∣ (S+h)^3-n) :
    M^2 ≤ |gap n (2*S+h) h| := by
  obtain ⟨u,hu⟩ := hS
  obtain ⟨v,hv⟩ := hT
  have hd : M ∣ 3*S^2+3*S*h+h^2 := by
    apply hc.dvd_of_dvd_mul_left
    refine ⟨v-u, ?_⟩
    linear_combination hv-hu
  obtain ⟨q,hq⟩ := hd
  have hq' : 4*q*M = 3*(2*S+h)^2+h^2 := by
    linear_combination -4*hq
  have hr : (3*u-q*(S-h))*M = h^2*(2*S+h)-3*n := by
    linear_combination -3*hu+(S-h)*hq
  have hnz := nonzero hn hh hq' hr
  rw [evaluate hq' hr]
  apply Int.le_of_dvd (abs_pos.mpr (mul_ne_zero (pow_ne_zero _ hM) hnz))
  exact (dvd_abs _ _).mpr (dvd_mul_right _ _)

#print axioms factor
#print axioms evaluate
#print axioms quartic
#print axioms nonzero
#print axioms bound

end ThreeCubesResearch.Dec27GE.Spacing
