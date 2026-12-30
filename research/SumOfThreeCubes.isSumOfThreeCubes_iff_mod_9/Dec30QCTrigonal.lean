import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Scaling a pole of the rotated secant to a fixed trigonal curve. -/
namespace ThreeCubesResearch.QC

namespace Pole

variable {K : Type*} [Field K]

def delta (n z g : K) : K :=
  (4*z^3+5*n)*g^6-(4*z^6+10*n*z^3+13*n^2)*g^3+(z^3-n)^3

def F (w q : K) : K :=
  q^3-13*q^2+(36*w^3-5)*q+9*w^3-27*w^6

def A (w : K) : K := 27*w^3-46

def B (w : K) : K := 729*w^6-4455*w^3+4979

def T (w x : K) : K := x^3+12*A w*x-B w

set_option maxHeartbeats 600000

theorem project {n z g : K} (hg : g ≠ 0) :
    F (z/g) ((z^3-n)/g^3) = delta n z g/g^9 ∧
    (z/g)^3 - (z^3-n)/g^3 = n/g^3 := by
  unfold F delta
  constructor <;> field_simp <;> ring

theorem depressed (w q : K) : T w (3*q-13) = 27*F w q := by
  unfold T F A B
  ring

def H (w : K) : K := 27*w^6-37*w^3

theorem discriminant (w : K) : -4*(12*A w)^3-27*(B w)^2 =
    -19683*(H w-7)*(H w+25) := by
  unfold A B H
  ring

variable [CharZero K]

theorem simple (w : K) (hz : (H w-7)*(H w+25)=0) :
    3*w^2*(54*w^3-37)*(2*H w+18) ≠ 0 := by
  have hw : w ≠ 0 := by
    rintro rfl
    norm_num [H] at hz
  have hx : 54*w^3-37 ≠ 0 := by
    intro h
    have hv : 108*H w = -1369 := by unfold H;linear_combination (54*w^3-37)*h
    rcases mul_eq_zero.mp hz with hl|hr
    · have he : (2125:K)=0 := by linear_combination hv-108*hl
      norm_num at he
    · have he : (1331:K)=0 := by linear_combination 108*hr-hv
      norm_num at he
  have hy : 2*H w+18 ≠ 0 := by
    intro h
    have he : (1024:K)=0 := by linear_combination (2*H w+18)*h-4*hz
    norm_num at he
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hw)) hx) hy

theorem at_infinity {r R d : K} (hu : R ≠ d) (ha : 27*r^3-46=0)
    (ha₂ : 81*r^3*R^2 + 81*r^3*R*d - 276*d^2=0)
    (hb₁ : 4374*r^6*R-13365*r^3*(R+d)+29874*d=0) : False := by
  have h₂ : (138:K)*(R-d)*(R+2*d)=0 := by
    linear_combination ha₂-3*R*(R+d)*ha
  have h₁ : 6*(-1679*R+1184*d)=0 := by
    linear_combination hb₁-3*(54*R*r^3-73*R-165*d)*ha
  have h := (mul_eq_zero.mp h₂).resolve_left
    (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hu))
  have he : (9084:K)*(R-d)=0 := by linear_combination -h₁-990*h
  exact (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hu)) he

theorem affine {a b μ : K} (ha : a ≠ 0)
    (h₂ : 81*a^2*b=0) (h₃ : 27*a^3=μ^2*27)
    (h₀ : 27*b^3-46=μ^2*(-46)) (ht : B b=μ^3*4979) :
    b = 0 ∧ a^3 = 1 ∧ μ = 1 := by
  have hb := (mul_eq_zero.mp h₂).resolve_left
    (mul_ne_zero (by norm_num) (pow_ne_zero _ ha))
  subst b
  have hm : (46:K)*(μ^2-1)=0 := by linear_combination h₀
  have hm' := (mul_eq_zero.mp hm).resolve_left (by norm_num)
  have hx : (27:K)*(a^3-1)=0 := by linear_combination h₃+27*hm'
  unfold B at ht
  have hy : (4979:K)*(μ-1)=0 := by linear_combination -ht-4979*μ*hm'
  exact ⟨rfl, sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left (by norm_num)),
    sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left (by norm_num))⟩

#print axioms project
#print axioms depressed
#print axioms discriminant
#print axioms simple
#print axioms at_infinity
#print axioms affine

end Pole

end ThreeCubesResearch.QC
