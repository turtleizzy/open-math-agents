import Dec27IDFlexContent
import TangentPencil

/-! Two independent tangent centers can share the factor T³-nW³. -/
namespace ThreeCubesResearch.ID.Flex
open CubicPath TangentPencil CubeDescentFamily

section
variable {R : Type*} [CommRing R]

def gap (A : Point R) := A 1^2-A 2^2

/-- An auxiliary point of the tangent plane with two opposite coordinates. -/
def lift (n : R) (A : Point R) (T W : R) : Point R :=
  let j := n*A 3^2*W-A 0^2*T
  ![gap A*T,j,-j,gap A*W]

def row (n : R) (A : Point R) (T W : R) := third n A (lift n A T W)

theorem tangent (n : R) (A : Point R) (T W : R) :
    mix n A (lift n A T W)=0 := by
  simp [mix,lift,gap]
  ring

theorem value (n : R) (A : Point R) (T W : R) :
    surface n (lift n A T W)=(T^3-n*W^3)*gap A^3 := by
  simp [surface,lift]
  ring

theorem on {n : R} {A : Point R} (h : On n A) (T W : R) :
    On n (row n A T W) :=
  third_on h (tangent ..)

theorem common (n : R) (A : Point R) (T W : R) :
    W*row n A T W 0-T*row n A T W 3 =
      (T^3-n*W^3)*gap A^3*(W*A 0-T*A 3) ∧
    row n A T W 1+row n A T W 2 =
      (T^3-n*W^3)*gap A^3*(A 1+A 2) := by
  simp only [row,third,value]
  change
    W*(_*A 0-_* (gap A*T))-T*(_*A 3-_* (gap A*W)) = _ ∧
    (_*A 1-_* (n*A 3^2*W-A 0^2*T))+(_*A 2-_* -(n*A 3^2*W-A 0^2*T)) = _
  constructor <;> ring

end

variable {m T W n k : ℤ}

theorem root (hg : m ∣ T^3-n*W^3) (hw : IsCoprime m W) :
    ∃ t : ℤ, m ∣ W*t-T ∧ m ∣ t^3-n := by
  have ⟨i,j,h⟩ := hw
  let t := j*T
  have htt : m ∣ W*t-T := ⟨-i*T,by unfold t; linear_combination T*h⟩
  refine ⟨t,htt,(hw.pow_right (n:=3)).dvd_of_dvd_mul_left ?_⟩
  have h₃ := dvd_mul_of_dvd_left htt ((W*t)^2+W*t*T+T^2)
  convert dvd_add h₃ hg using 1
  ring

theorem marked {t : ℤ} {P : Vector} {d : ℤ} (A : Point ℤ)
    (hg : m ∣ T^3-n*W^3) (hw : IsCoprime m W) (ht : m ∣ W*t-T)
    (hk : IsCoprime m k) (h0 : row n A T W 0=k*P 0)
    (h1 : row n A T W 1=k*P 1) (h2 : row n A T W 2=k*P 2)
    (h3 : row n A T W 3=k*d) : Mark m t d P := by
  have ⟨uu,vv⟩ := common n A T W
  rw [h0,h3] at uu
  rw [h1,h2] at vv
  constructor
  · apply (hw.mul_right hk).dvd_of_dvd_mul_left
    obtain ⟨a,ha⟩ := hg
    obtain ⟨b,hb⟩ := ht
    refine ⟨a*gap A^3*(W*A 0-T*A 3)-k*d*b,?_⟩
    linear_combination uu+gap A^3*(W*A 0-T*A 3)*ha-k*d*hb
  · apply hk.dvd_of_dvd_mul_left
    rw [mul_add,vv]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hg _) _

#print axioms on
#print axioms common
#print axioms root
#print axioms marked

end ThreeCubesResearch.ID.Flex
