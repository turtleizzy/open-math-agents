import Dec30QCLineLift

/-! Clearing the first coordinate by a congruence modulo the cube of the norm. -/
namespace ThreeCubesResearch.QC

namespace Line

variable {M N R S x y z n L e : ℤ}

def Z (M R S L : ℤ) := 3*M*(R-S)*L+(2*R-S)

def H (M R S L : ℤ) :=
  27*L^3*M^3*(R-2*S)+3*L^3*S^2+27*L^2*M^2*(2*R-3*S)+
    36*L*M*(R-S)+4*(2*R-S)

theorem cube (hf : Frame M N R S) (h : Test M N R S n L e) :
    Z M R S L ^ 3=N^3*(H M R S L - 3*S^2*P M N S*n) := by
  calc
    _ = N^3*H M R S L - 3*S^2*(P M N S*L^3+
        (2*R-S+3*M*(R-2*S)*L)*(1+3*M*L)) := by
          unfold P Z H
          rw [←hf.size]
          ring
    _ = _ := by
      rw [←h.mark]
      linear_combination 3*S^2*P M N S*h.level

theorem first_int (hf : Frame M N R S) (h : Test M N R S n L e) :
    N ∣ L-3*M^2*e := by
  obtain ⟨a,ha⟩ := (Int.pow_dvd_pow_iff (by decide : 3≠0)).mp ⟨_,cube hf h⟩
  apply hf.cop.dvd_of_dvd_mul_left
  refine ⟨a-N^2*e,?_⟩
  have hm := h.mark
  unfold P at hm
  unfold Z at ha
  linear_combination ha + hm

#print axioms cube
#print axioms first_int

end Line

end ThreeCubesResearch.QC
