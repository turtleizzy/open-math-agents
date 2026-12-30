import Dec30QCKitRaw

/-! No common polar vanishing at the Richmond direction modulo a good denominator prime. -/
namespace ThreeCubesResearch.QC

namespace Kit
open Stride FX.Mesh

section
variable {K : Type*} [CommRing K]
def re (a b d t : K) :=
  a*(1+t^3)^2 + b*(3*t-1-t^3)^2 + d*(3*t*(1-t))^2
def rc (a b d t : K) :=
  a^2*(1+t^3) + b^2*(3*t-1-t^3) + d^2*(3*t*(1-t))
def rg (a b d t : K) := t*(1-t+t^2)*rc a b d t
end

section
variable {K : Type*} [Field K] {a b d x y z t : K}

theorem polar_flat (ha : a≠0) (hb : b≠0) (hd : d≠0) (f : a^3+b^3+d^3=0)
    (e : a*x^2 + b*y^2 + d*z^2=0) (c : a^2*x+b^2*y+d^2*z=0) :
    x^3+y^3+z^3=0 := by
  have h : a * ((b*x-a*y)*(d*x-a*z))=0 := by
    linear_combination b*d*e-(d*y+b*z)*c+y*z*f
  have l : b^2*(b*x-a*y)+d^2*(d*x-a*z)=0 := by linear_combination x*f-a*c
  have g : b*x=a*y ∧ d*x=a*z := by
    rcases mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left ha) with u|v
    · rw [u,mul_zero,zero_add] at l
      exact ⟨sub_eq_zero.mp u,sub_eq_zero.mp ((mul_eq_zero.mp l).resolve_left (pow_ne_zero _ hd))⟩
    rw [v,mul_zero,add_zero] at l
    exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp l).resolve_left (pow_ne_zero _ hb)),sub_eq_zero.mp v⟩
  apply mul_left_cancel₀ (pow_ne_zero 3 ha)
  rw [mul_zero,mul_add,mul_add,←mul_pow a y,←mul_pow a z,←g.1,←g.2]
  linear_combination x^3*f

theorem polar_nonzero (h3 : (3:K)≠0) (ha : a≠0) (hb : b≠0) (hd : d≠0)
    (f : a^3+b^3+d^3=0) (e : re a b d t=0) : rg a b d t ≠ 0 := by
  have nz : t≠0 := by
    intro u
    rw [u] at e
    have l : a+b=0 := by simpa [re] using e
    apply pow_ne_zero 3 hd
    linear_combination f-(a^2-a*b+b^2)*l
  have h : 1-t+t^2≠0 := by
    intro u
    have u₁ : 1+t^3=0 := by linear_combination (t+1)*u
    have u₂ : 3*t-1-t^3=3*t := by linear_combination -u₁
    have u₃ : 3*t*(1-t)=3 := by linear_combination -3*u
    unfold re at e
    rw [u₁,u₂,u₃] at e
    have l : d= -(b*t^2) := by
      apply mul_left_cancel₀ (pow_ne_zero 2 h3)
      linear_combination e
    have s : (t^2)^3=1 := by linear_combination (t^3-1)*u₁
    rw [l] at f
    apply pow_ne_zero 3 ha
    linear_combination f+b^3*s
  unfold rg
  intro bad
  have c := (mul_eq_zero.mp bad).resolve_left (mul_ne_zero nz h)
  have y := polar_flat ha hb hd f e c
  apply mul_ne_zero (pow_ne_zero 2 h3) (mul_ne_zero nz (pow_ne_zero 3 h))
  linear_combination y
end

#print axioms polar_nonzero

end Kit

end ThreeCubesResearch.QC
