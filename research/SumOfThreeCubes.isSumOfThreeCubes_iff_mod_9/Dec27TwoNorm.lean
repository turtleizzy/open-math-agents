import Dec26GridCubic
import Mathlib

/-! Compute the norm of a three by three array in either order. -/

namespace ThreeCubesResearch.TwoNorm
open NormGrid
noncomputable section

abbrev Row := Vec ℚ
abbrev Array3 := Vec Row

def transpose (W : Array3) : Array3 :=
  ⟨⟨W.r.r,W.s.r,W.t.r⟩,⟨W.r.s,W.s.s,W.t.s⟩,⟨W.r.t,W.s.t,W.t.t⟩⟩

def plus (A B : Row) : Row := ⟨A.r+B.r,A.s+B.s,A.t+B.t⟩
def prod (d : ℚ) (A B C : Row) := mul d (mul d A B) C
def cube (d : ℚ) (A : Row) := prod d A A A

/-- Rows are the coefficients of the outer generator, whose cube is m.
Each entry is in the basis of the inner generator, whose cube is d. -/
def collapse (m d : ℚ) (W : Array3) : Row :=
  plus (plus (cube d W.r) (sc m (cube d W.s)))
    (plus (sc (m^2) (cube d W.t)) (sc (-3*m) (prod d W.r W.s W.t)))

def value (z : ℂ) (A : Row) : ℂ := A.r + A.s*z + A.t*z^2

variable {a b ω : ℂ} {m d : ℚ}

private theorem coeff_mul (hb : b^3=d) (A B : Row) :
    value b (mul d A B) = value b A * value b B := by
  unfold value mul
  push_cast
  rw [←hb]
  ring

private theorem coeff_plus (A B : Row) :
    value b (plus A B) = value b A + value b B := by
  unfold value plus
  push_cast
  ring

private theorem coeff_sc (c : ℚ) (A : Row) :
    value b (sc c A) = c * value b A := by
  unfold value sc
  push_cast
  ring

def both (W : Array3) (a b : ℂ) :=
  value b W.r + value b W.s*a + value b W.t*a^2

private theorem exchange (W : Array3) (a b : ℂ) :
    both (transpose W) b a = both W a b := by
  simp only [both,value,transpose]
  ring

private theorem factor (hω : ω^2+ω+1=0) (a x y z : ℂ) :
    x^3+a^3*y^3+(a^3)^2*z^3-3*a^3*x*y*z =
    (x+y*a+z*a^2)*(x+y*(a*ω)+z*(a*ω)^2)*(x+y*(a*ω^2)+z*(a*ω^2)^2) := by
  have hc : ω^3=1 := by linear_combination (ω-1)*hω
  have h4 : (ω^2)^2=ω := by linear_combination ω*hc
  rw [mul_pow a ω 2,mul_pow a (ω^2) 2,h4,show ω^2 = -ω-1 by linear_combination hω]
  linear_combination (x+a*y+a^2*z)*(a*y-a^2*z)^2*hω

private theorem inner (hω : ω^2+ω+1=0) (hb : b^3=d) (A : Row) :
    ((N d A : ℚ) : ℂ) = value b A * value (b*ω) A * value (b*ω^2) A := by
  unfold N value
  push_cast
  rw [← hb]
  exact factor hω _ _ _ _

private theorem outer (hω : ω^2+ω+1=0) (ha : a^3=m) (hb : b^3=d) (W : Array3) :
    value b (collapse m d W) = both W a b * both W (a*ω) b * both W (a*ω^2) b := by
  simp only [collapse,coeff_plus,coeff_sc,cube,prod,coeff_mul hb,both]
  push_cast
  rw [← ha, ← factor hω a (value b W.r) (value b W.s) (value b W.t)]
  ring

theorem symmetry (m d : ℚ) (W : Array3) :
    N d (collapse m d W) = N m (collapse d m (transpose W)) := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (m:ℂ) (by decide : 0 < 3)
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (d:ℂ) (by decide : 0 < 3)
  obtain ⟨ω,ho⟩ : ∃ ω : ℂ, IsPrimitiveRoot ω 3 :=
    ⟨_,Complex.isPrimitiveRoot_exp 3 (by decide)⟩
  have hw := ho.pow_eq_one
  have hω : ω^2+ω+1=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (ho.ne_one (by decide)))
    linear_combination hw
  have hw2 : (ω^2)^3=1 := by rw [← pow_mul,Nat.mul_comm 2 3,pow_mul,hw,one_pow]
  have ha1 : (a*ω)^3=m := by rw [mul_pow,hw,ha,mul_one]
  have ha2 : (a*ω^2)^3=m := by rw [mul_pow,hw2,ha,mul_one]
  have hb1 : (b*ω)^3=d := by rw [mul_pow,hw,hb,mul_one]
  have hb2 : (b*ω^2)^3=d := by rw [mul_pow,hw2,hb,mul_one]
  apply Rat.cast_injective (α := ℂ)
  rw [inner hω hb,inner hω ha,outer hω ha hb,outer hω ha hb1,outer hω ha hb2,
    outer hω hb ha,outer hω hb ha1,outer hω hb ha2]
  simp only [exchange]
  ac_rfl

end
end ThreeCubesResearch.TwoNorm
