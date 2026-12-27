import Dec27ReciprocalCapture

/-! Three explicit order-element constructions with the divisibility condition nk=3z. -/
namespace ThreeCubesResearch.ReciprocalPlane.Turn
open Compression

def dr (y : ℤ) := 3*y^3-30*y^2+60*y+10
def ds (y : ℤ) := 1+3*y*(13-y-y^2)
def dt (y : ℤ) := 2*y^2-6*y-5

variable {d n k z y : ℤ}

theorem small_unit (hn : n=z^3+d) (hk : n*k=3*z) : norm d 1 (k*z) k=1 := by
  unfold norm
  linear_combination d*k^2*(hk-k*hn)

theorem unit_step (hn : n=z^3+d) (hk : n*k=3*z) (hy : y=k*z^2) (r s t : ℤ) :
    norm d (z*(r+(3-y)*(s+y*t))) (s+y*r+y*(3-y)*t) (k*z*(t+s+r)) =
      norm d (z*r) s (k*z*t) := by
  have h := norm_mul d (z*r) s (k*z*t) 1 (k*z) k
  rw [small_unit hn hk,mul_one] at h
  rw [←h]
  congr 1
  · unfold p₀
    rw [hy]
    linear_combination -(s+k*z^2*t)*(hk-k*hn)
  · unfold p₁
    rw [hy]
    linear_combination -k*z*t*(hk-k*hn)
  · unfold p₂
    ring

theorem tenth (hn : n=z^3+d) (hk : n*k=3*z) (hy : y=k*z^2) :
    norm d (z*dr y) (ds y) (-3*k*z*dt y) = n := by
  have h1 : norm d (z*(4-y)) (1+y) (k*z*2)=n := by
    convert unit_step hn hk hy 1 1 0 using 1
    · congr 1 <;> ring
    · unfold norm
      linear_combination hn
  have h2 : norm d (z*(7+7*y-3*y^2)) (1+11*y-3*y^2) (k*z*7)=n := by
    rw [←h1]
    convert unit_step hn hk hy (4-y) (1+y) 2 using 1
    congr 1 <;> ring
  rw [←h2]
  convert unit_step hn hk hy (7+7*y-3*y^2) (1+11*y-3*y^2) 7 using 1
  unfold dr ds dt
  congr 1 <;> ring

theorem inverse (hn : n=z^3+d) (hk : n*k=3*z) (hy : y=k*z^2) :
    norm d (z*(y-2)) (1-y) (k*z)=n := by
  have h := unit_step hn hk hy (y-2) (1-y) 1
  rw [mul_one (k*z)] at h
  rw [←h,show y-2+(3-y)*(1-y+y*1)=1 by ring,
    show 1-y+y*(y-2)+y*(3-y)*1=1 by ring,
    show 1+(1-y)+(y-2)=0 by ring]
  unfold norm
  linear_combination -hn

theorem inverse_uv (hn : n=z^3+d) (hk : n*k=3*z) (hy : y=k*z^2) :
    U d (z*(y-2)) 1 (k*z) (1-y)=2*z ∧ V (z*(y-2)) 1 (k*z) (1-y)= -1 := by
  subst y
  unfold U V
  exact ⟨by linear_combination k*z^2*(hk-k*hn),by ring⟩

theorem inverse_denominator (hn : n=z^3+d) (hk : n*k=3*z) (hy : y=k*z^2) :
    theta d (z*(y-2)) (1-y) (k*z)=1+3*y^2 ∧ H (k*z) (1-y) d=3*y-1 := by
  obtain ⟨hu,hv⟩ := inverse_uv hn hk hy
  unfold theta J
  rw [hu,hv]
  have h := align d (z*(y-2)) 1 (k*z) (1-y)
  rw [hu,hv,one_mul] at h
  rw [←h,hy]
  constructor <;> ring

#print axioms tenth
#print axioms inverse
#print axioms inverse_denominator
end ThreeCubesResearch.ReciprocalPlane.Turn
