import Mathlib

/-! An elementary cuspidal parameter for singular norm quotients at fixed displacement. -/
namespace ThreeCubesResearch.IX.Defect

section
variable {R : Type*} [CommRing R]

def Q (X Z : R) := X^2-X*Z+Z^2

def row (n e X Y Z : R) : Prop :=
  Y^3-n = (X+Z-e)*Q X Z

def polynomial (n e a Z : R) :=
  -4*(3*a-e)*Z^3+3*e*(4*a-e)*Z^2-6*a^2*e*Z-
    3*a^4+4*a^3*e-4*(3*a-e)*n

theorem square {n e a Y Z : R} (h : row n e (Y+a) Y Z) :
    (2*(3*a-e)*Y+e*Z+3*a^2-2*a*e)^2 = polynomial n e a Z := by
  unfold row Q at h
  unfold polynomial
  linear_combination -4*(3*a-e)*h

theorem special (n a Y Z : R) :
    row n (3*a) (Y+a) Y Z ↔ a^3-n = (Z-a)*(3*a*Y+(Z-a)^2) := by
  unfold row Q
  constructor <;> intro h <;> linear_combination h

def disc (A B C D : R) :=
  B^2*C^2 - 4*A*C^3 - 4*B^3*D - 27*A^2*D^2 + 18*A*B*C*D

def V (a e : R) := a*(3*a^2-3*a*e+e^2)

def cusp (n u v : R) :=
  (u^3-3*v+8*n)^2*n-(4*n-v)^3

theorem v_relation (a e : R) : 9*V a e=(3*a-e)^3+e^3 := by
  unfold V
  ring

theorem discriminant (n e a : R) :
    disc (-4*(3*a-e)) (3*e*(4*a-e)) (-6*a^2*e)
      (-3*a^4+4*a^3*e-4*(3*a-e)*n) =
        -432*(3*a-e)*cusp n (3*a-e) (V a e) := by
  unfold disc cusp V
  ring

end

private theorem param {w y : ℚ} (h : y^2=w^3) :
    ∃ r : ℚ, w=r^2 ∧ y=r^3 := by
  by_cases hw : w=0
  · subst w
    norm_num at h
    exact ⟨0,by norm_num,by simpa⟩
  refine ⟨y/w, ?_, ?_⟩
  · field_simp
    linear_combination -h
  · field_simp
    linear_combination -y*h

theorem cusp_param {n a e : ℚ} (hn : n ≠ 0)
    (hg : cusp n (3*a-e) (V a e)=0) :
    ∃ k : ℚ, ((3*a-e)/3)^3=n*k^2*(k+1) ∧
      (-e/3)^3=n*k*(k+2)^2 := by
  let w := (4*n-V a e)/n
  let y := ((3*a-e)^3-3*V a e+8*n)/n
  have hc : y^2=w^3 := by
    unfold cusp at hg
    unfold y w
    field_simp
    linear_combination hg
  obtain ⟨r, hw, hy⟩ := param hc
  unfold w at hw
  unfold y at hy
  rw [div_eq_iff hn] at hw hy
  refine ⟨(r-2)/3, ?_, ?_⟩
  · linear_combination (hy-3*hw)/27
  · have hv := v_relation a e
    linear_combination (hy+6*hw+hv)/27

#print axioms square
#print axioms special
#print axioms discriminant
#print axioms cusp_param

end ThreeCubesResearch.IX.Defect
