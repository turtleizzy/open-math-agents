import Mathlib

/-! A family of rational displaced rows on quadratic conics. -/
namespace ThreeCubesResearch.IX.CrossMaster

set_option maxHeartbeats 2600000

def disp (R d P L : ℚ) : ℚ := (P-2)^2+R*(R+d^2-4-3*L^2)
def part (R P L : ℚ) : ℚ := L^2+R+2*(P-2)
def mix (R P L : ℚ) : ℚ := L^2+6*R+3*(P-2)
def x (R d P L : ℚ) : ℚ := (9-disp R d P L+2*L*mix R P L)/18
def z (R P L : ℚ) : ℚ := -part R P L/3
def base (R d P : ℚ) : ℚ := 18*R+4*P+2*d^2-7
def side (R d P : ℚ) : ℚ := (R+1)^2+d^2*(4*R+P)
def conic (R d P L : ℚ) : ℚ :=
  d*((P-d)^2-3*R*L^2) - (2-d)*((R+1)^2+d*(d-6)*(R+1)+8*d)
def level (R d : ℚ) : ℚ := (d^2-R-1)^3*(R+1)/(27*d^2)

theorem symmetry (R d P L : ℚ) :
    conic R d P L = d*(disp R d P L + base R d P)-2*side R d P := by
  unfold conic disp base side
  ring

/-- The two conics with opposite values of the second parameter
control the error in the displaced row. -/
theorem identity (R d P L : ℚ) :
    108*d^2*(x R d P L ^ 3 + (1-x R d P L)^3 + z R P L ^ 3 -
      (1-x R d P L+z R P L)*disp R d P L/3) -
      4*(d^2-R-1)^3*(R+1) = conic R d P L * conic R (-d) P L := by
  unfold x z disp conic mix part
  ring

theorem row (R d P L : ℚ) (hd : d ≠ 0) (h : conic R d P L = 0) :
    x R d P L ^ 3 + (1-x R d P L)^3 + z R P L ^ 3 =
      level R d + (1-x R d P L+z R P L)*disp R d P L/3 := by
  have g := identity R d P L
  rw [h, zero_mul] at g
  unfold level
  field_simp
  linear_combination 3*g/4

theorem scale (R d P L f : ℚ) (hd : d ≠ 0) (h : conic R d P L = 0) :
    (f*x R d P L)^3 + (f*(1-x R d P L))^3 + (f*z R P L)^3 =
      f^3*level R d + 3*(f*(1-x R d P L)+f*z R P L)*(f^2*disp R d P L/9) := by
  linear_combination f^3 * row R d P L hd h

theorem zero_iff (R d P L : ℚ) (hd : d ≠ 0) (h : conic R d P L = 0) :
    disp R d P L = 0 ↔ d*base R d P = 2*side R d P := by
  rw [symmetry] at h
  constructor
  · intro g
    linear_combination h-d*g
  · intro g
    apply mul_left_cancel₀ hd
    linear_combination h-g

#print axioms symmetry
#print axioms identity
#print axioms scale
#print axioms zero_iff

end ThreeCubesResearch.IX.CrossMaster
