import Mathlib

/-! Eliminating the shared-direction price in the block argument. -/
namespace ThreeCubesResearch.IX.Block

/-- The first scalar test uses the price r on the common rational
direction and the order p of the corresponding coefficient of U. -/
theorem first {a l e k g w H y d i j o c A M z p r u : ℝ}
    (ha : a=e+l) (he : e=k+g)
    (hz : z = M+c+e*y-(l+1)*w-d)
    (hm : M < A+d+(o+1)*w+p)
    (hA : A = (a+1/2)*w-c-k*H)
    (hu : (o+i)*w ≤ u) (hd : d ≤ j*w)
    (hs : (a+1/2)*w+p-c-M-g*(w+y) < 3/2*r+1/2*z-3/2*u) :
    (2*e-5/2+3*i-5*g-2*j)*w-p+3*k*(H-w)-(e+2*g)*y < 3*r := by
  rw [ha] at hs hA
  rw [he] at hs hz hA ⊢
  linarith

/-- Combining the real comparison with the first scalar test gives
the final inequality needed for all the cases. -/
theorem final_bound {L R w v e k g H G y t D Z i j J A B p q r : ℝ}
    (he : e=k+g)
    (hy : 0 ≤ y) (ht : 0 ≤ t)
    (hiy : 5*(i-g) ≤ 2*k) (hjt : 6*(j-g) ≤ 3*e)
    (hA : A ≤ (L+1/2+g-2*i)*w-k*(H-w)+(i-g)*y)
    (hB : B ≤ (R+1/2+g-2*j)*v-k*(G-v)+(j-g)*t)
    (hp : (L-1)*w-(i-g)*y ≤ p) (hq : (R-1)*v-(j-g)*t ≤ q)
    (h₁ : (2*e-5/2+3*i-5*g-2*J)*w-p+3*k*(H-w)-(e+2*g)*y < 3*r)
    (h₂ : r ≤ D+A+B-Z-p-q+e*(H+G-w-v-y-t)) :
    (2*e-L-6+9*i-8*g-2*J)*w+3*k*(H-w) <
      (9/2+3*g-6*j)*v+3*(D-Z)+3*g*(H+G-w-v) := by
  have h₃ := mul_le_mul_of_nonneg_right hiy hy
  have h₄ := mul_le_mul_of_nonneg_right hjt ht
  rw [he] at h₁ h₂ h₄ ⊢
  linarith

#print axioms first
#print axioms final_bound

end ThreeCubesResearch.IX.Block
