import Mathlib.Tactic

/-! A rational cubic-field trace preserving the prescribed target. -/
namespace ThreeCubesResearch.FieldFlexTrace

theorem inverse_identity {a b k u v : ℚ} (hb : b≠0) (hu : u≠0)
    (he : 6*b^3*(v^2-u^3)=k^2*((u-a)^3-2*b^3)) :
    ((k+v)/u)^3+((k-v)/u)^3+(k*(a/u-1)/b)^3=6*k := by
  field_simp
  linear_combination k*he

theorem determinant_factor {r s : ℚ} :
    let h := 2*r^2
    let j := 2*r*s
    let l := -s^2
    let a := h^2+4*j*l
    let b := 2*h*j+2*l^2
    j*b+a*l=12*r*s^2*(r^3+s^3) ∧
    h^3+2*j^3+4*l^3-6*h*j*l=4*(2*r^6+10*r^3*s^3-s^6) := by
  dsimp
  constructor <;> ring

theorem interpolation {h j l a b : ℚ} (ha : a=h^2+4*j*l)
    (hb : b=2*h*j+2*l^2) (hc : j^2+2*h*l=0) (x : ℚ) :
    let L := j*b+a*l
    let N := a^3+2*b^3
    let W := L*x^2+(h*b^2-a*j*b-2*a^2*l)*x+l*N
    W^2-b^4*x^3=((x-a)^3-2*b^3)*(L^2*x-l^2*N) := by
  subst a b
  dsimp
  linear_combination
    ((2*h*j+2*l^2)^2*x*((h^2+4*j*l)*x^2-2*(h^2+4*j*l)^2*x+
      (h^2+4*j*l)^3+2*(2*h*j+2*l^2)^3))*hc

theorem explicit_example : (507:ℤ)^3+493^3+(-630)^3=100000 := by norm_num

theorem final_three_test : ∀ d n : ZMod 9,
    64*(1-3*d)=n^2*(1-3*d) → n=1 ∨ n= -1 := by decide +kernel

#print axioms inverse_identity
#print axioms determinant_factor
#print axioms interpolation
#print axioms explicit_example
#print axioms final_three_test
end ThreeCubesResearch.FieldFlexTrace
