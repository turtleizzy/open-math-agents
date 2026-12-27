import Dec27CurveScale

/-! Freeing the denominator in the sextic section. -/

namespace ThreeCubesResearch.CurveScale.Hom

section
variable {A : Type*} [CommRing A]

def U (v k : A) := v*k
def J (h k : A) := h^2+h*k+k^2
def M (v h k : A) := (v+k)^3-2*k^3+3*v*k*h
def R (v h k : A) := h*J h k-v*((v+k)^2+2*h*k)
def D (v h k g : A) := (v*h+v*k+k^2)*g+3*v*k*J h k
def C (v h k g : A) := v*g+v*h^2-3*h^2*k-2*h*v^2-4*h*v*k-3*h*k^2-2*v^3-5*v^2*k-3*k^3
def L (v h k : A) := -h^2*v-h^2*k-h*v^2+3*h*v*k-2*h*k^2+2*v^3+4*v^2*k+2*v*k^2-3*k^3
def P (v h k g : A) := C v h k g*g+3*v*k*L v h k

variable {v h k g : A}

theorem residue : k ∣ R v h k ↔ k ∣ h^3-v^3 := by
  have he : R v h k = h^3-v^3 + k*(h^2+h*k-2*v^2-v*k-2*h*v) := by
    unfold R J
    ring
  rw [he, dvd_add_left (dvd_mul_right _ _)]

set_option maxHeartbeats 5200000 in
theorem norm (hr : R v h k=k*g) :
    D v h k g ^ 3 = M v h k ^ 2 * g^3 + U v k *
      (P v h k g ^ 2 - 9*U v k*M v h k*P v h k g + 27*U v k ^ 2*M v h k ^ 2) := by
  unfold R J at hr
  unfold D M P C U J L
  linear_combination v * (g^3*v^2 +
    g^2*k*(-9*h*k^2 + 6*h*k*v + 8*h*v^2 - 9*k^3 - 6*k^2*v + 15*k*v^2 + 4*v^3) +
    3*g*k^2*v*(9*h^2*v + 3*h*k^2 + 14*h*k*v + 2*h*v^2 - 3*k^3 + 12*k^2*v + k*v^2 - 2*v^3) +
    9*k^3*v^2*(3*h^3 + 6*h^2*k + 8*h*k^2 + 4*h*k*v - h*v^2 + 3*k^3 + 4*k^2*v +
      2*k*v^2 + v^3)) * hr

theorem cubes (hr : R v h k=k*g) :
    P v h k g ^ 3 + (9*U v k*M v h k - P v h k g)^3 + (3*M v h k*g)^3 =
      M v h k*(3*D v h k g)^3 := by
  rw [mul_pow 3 (D v h k g), norm hr]
  ring

end

end ThreeCubesResearch.CurveScale.Hom
