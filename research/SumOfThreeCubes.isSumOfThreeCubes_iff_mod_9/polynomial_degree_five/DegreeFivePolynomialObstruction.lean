import DegreeFiveCertificateStep17Conclusion
import DegreeFiveCenteredNormalization
import DegreeFiveCenteredZero

/-! No nonconstant linear polynomial over the rationals is a sum of cubes
of three polynomials of degree at most five. -/

namespace ThreeCubesResearch.DegreeFiveCertificate

theorem nonzero_impossible {a v w z : ℚ} (h : DegreeFiveCenteredEquations.NonzeroChart a v w z) :
    False := DegreeFiveCenteredHorner.nonzero_nonvanishing z
      ((eval_step16 a v w z).symm.trans (step17_vanishes a v w z h))

open Polynomial

theorem no_linear_section_deg_le_five {x y z : ℚ[X]} {m n : ℚ} (hm : m ≠ 0)
    (dx : x.natDegree ≤ 5) (dy : y.natDegree ≤ 5) (dz : z.natDegree ≤ 5) :
    x ^ 3 + y ^ 3 + z ^ 3 ≠ C m * X + C n := by
  intro eqn
  obtain ⟨a, v, w, t, h | h⟩ := DegreeFiveCenteredNormalization.of_bounded_section hm dx dy dz eqn
  · exact DegreeFiveCenteredZero.impossible _ _ _ _ h
  · exact nonzero_impossible h

#print axioms nonzero_impossible
#print axioms no_linear_section_deg_le_five

end ThreeCubesResearch.DegreeFiveCertificate
