import UniformNormSlices
/-! Integer Bézout certificate bounding the common divisors of the two uniform norm coordinates. -/

namespace ThreeCubesResearch.UniformNormSlices
variable {R : Type*} [CommRing R]

def resultantBound (n : R) : R :=
  19683*n^6-39366*n^5+4374*n^4-2916*n^3-891*n^2-54*n-1

private def firstBezout (n h : R) : R :=
  (-2916 * n^4 + 3888 * n^3 - 1080 * n^2 - 144 * n - 4) * h^8
  + (-11664 * n^4 + 17010 * n^3 - 3834 * n^2 - 576 * n - 16) * h^7
  + (-21141 * n^4 + 32319 * n^3 - 5589 * n^2 - 936 * n - 25) * h^6
  + (5832 * n^5 - 36207 * n^4 + 48087 * n^3 - 6435 * n^2 - 1072 * n - 27) * h^5
  + (14580 * n^5 - 44226 * n^4 + 45981 * n^3 - 2196 * n^2 - 601 * n - 15) * h^4
  + (2916 * n^5 - 24543 * n^4 + 19683 * n^3 - 1179 * n^2 - 238 * n - 5) * h^3
  + (-2916 * n^6 - 486 * n^5 + 1107 * n^4 + 6093 * n^3 - 1111 * n^2 - 126 * n - 3) * h^2
  + (-2916 * n^6 + 40338 * n^5 - 53082 * n^4 + 11763 * n^3 + 3290 * n^2 + 177 * n + 3) * h^1
  + (11664 * n^6 + 972 * n^5 - 28188 * n^4 - 2583 * n^3 - 664 * n^2 - 49 * n - 1)

private def secondBezout (n h : R) : R :=
  (1458 * n^4 - 1944 * n^3 + 540 * n^2 + 72 * n + 2) * h^8
  + (-729 * n^4 + 243 * n^3 - 513 * n^2 - 36 * n - 1) * h^7
  + (-12393 * n^4 + 17739 * n^3 - 4617 * n^2 - 666 * n - 19) * h^6
  + (-2916 * n^5 - 31104 * n^4 + 49221 * n^3 - 10512 * n^2 - 1651 * n - 45) * h^5
  + (-729 * n^5 - 58806 * n^4 + 96444 * n^3 - 16803 * n^2 - 2647 * n - 69) * h^4
  + (11664 * n^5 - 87237 * n^4 + 125145 * n^3 - 13707 * n^2 - 2536 * n - 65) * h^3
  + (1458 * n^6 - 19440 * n^5 - 47574 * n^4 + 98892 * n^3 - 12202 * n^2 - 1998 * n - 48) * h^2
  + (1458 * n^6 - 46413 * n^5 + 30915 * n^4 + 58635 * n^3 - 7072 * n^2 - 1065 * n - 24) * h^1
  + (-5832 * n^6 - 486 * n^5 - 12150 * n^4 + 35190 * n^3 + 332 * n^2 - 178 * n - 4)

theorem bezout (n h a : R) (cond : n=h^3-3*a) :
    firstBezout n h * constCoord n h a + secondBezout n h * omegaCoord n h a = resultantBound n := by
  subst n
  unfold firstBezout secondBezout constCoord omegaCoord mid resultantBound
  ring

theorem common_divisor {n h a q : ℤ} (cond : n=h^3-3*a)
    (hx : q∣constCoord n h a) (hy : q∣omegaCoord n h a) : q∣resultantBound n := by
  rw [←bezout n h a cond]
  exact dvd_add (dvd_mul_of_dvd_right hx _) (dvd_mul_of_dvd_right hy _)

theorem small_units :
    (∀ n : ZMod 2, resultantBound n≠0) ∧ (∀ n : ZMod 3, resultantBound n≠0) ∧
    (∀ n : ZMod 5, resultantBound n≠0) ∧ (∀ n : ZMod 7, resultantBound n≠0) := by decide

#print axioms bezout
#print axioms common_divisor
#print axioms small_units
end ThreeCubesResearch.UniformNormSlices
