import Mathlib

/-! The Pell Laurent coordinate and simple zeros after reduction. The geometric obstruction is in Dec30IXTorus.md. -/
namespace ThreeCubesResearch.IX.Torus

variable {R : Type*} [CommRing R]

def K (n c : R) := 4*c^6 - n^2
def A (n c d : R) := -(3*c^6-c^3*d)*(K n c+n*d)
def B (n c d : R) := 6*n*c^6*d
def C (n c d : R) := (3*c^6+c^3*d)*(K n c-n*d)
def D (n c d : R) := 2*c^2*d*K n c

theorem laurent (n c d t s T S r u : R)
    (hT : T = (3*c^6-c^3*d)*t+(3*c^6+c^3*d)*s)
    (hS : d*S = -(3*c^6-c^3*d)*t+(3*c^6+c^3*d)*s)
    (hr : K n c*r=T-6*c^6) (hu : 2*c^2*u=S-n*r) :
    D n c d*u = A n c d*t+B n c d+C n c d*s := by
  unfold A B C D
  linear_combination d*K n c*hu + K n c*hS - n*d*hr - n*d*hT

theorem norm {n c d : R} (hd : d^2=3*K n c) :
    A n c d*C n c d = 4*c^6*d^2*(n^2-c^6)^2 := by
  unfold A C K
  unfold K at hd
  ring_nf
  simp only [show d^4 = (3*(4*c^6-n^2))^2 by rw [show d^4=(d^2)^2 by ring,hd], hd]
  ring

theorem discr {n c d : R} (hd : d^2=3*K n c) :
    B n c d^2-4*A n c d*C n c d=4*c^6*d^2*K n c*(4*n^2-c^6) := by
  rw [mul_assoc 4, norm hd]
  unfold B K
  ring

theorem nonzero [IsDomain R] {c d : R} (hc : c ≠ 0) (h2 : (2:R) ≠ 0)
    (h3 : (3:R) ≠ 0) (hd : d^2=3*K 0 c) :
    A 0 c d ≠ 0 ∧ B 0 c d = 0 ∧ C 0 c d ≠ 0 ∧ D 0 c d ≠ 0 := by
  have h4 : (4:R) ≠ 0 := by rw [show (4:R)=2*2 by ring]; exact mul_ne_zero h2 h2
  have hK : K 0 c ≠ 0 := by simpa [K] using mul_ne_zero h4 (pow_ne_zero 6 hc)
  have hd2 : d^2 ≠ 0 := by rw [hd]; exact mul_ne_zero h3 hK
  have hd0 : d ≠ 0 := by intro h; simp [h] at hd2
  have hAC : A 0 c d*C 0 c d ≠ 0 := by
    rw [norm hd]
    simp [h4, hc, hd0]
  exact ⟨left_ne_zero_of_mul hAC, by simp [B], right_ne_zero_of_mul hAC, by
    unfold D
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 (pow_ne_zero 2 hc)) hd0) hK⟩

theorem simple [IsDomain R] {a b t : R} (ha : a ≠ 0) (hb : b ≠ 0)
    (h2 : (2:R) ≠ 0) (h : a*t^2+b=0) : t ≠ 0 ∧ 2*a*t ≠ 0 := by
  have ht : t ≠ 0 := by intro he; simp [he, hb] at h
  exact ⟨ht, mul_ne_zero (mul_ne_zero h2 ha) ht⟩

#print axioms laurent
#print axioms norm
#print axioms discr
#print axioms nonzero
#print axioms simple

end ThreeCubesResearch.IX.Torus
