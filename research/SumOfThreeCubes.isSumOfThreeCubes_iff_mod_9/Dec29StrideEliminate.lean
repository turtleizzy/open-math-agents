import Dec29StrideBits

/-! Elimination at a stationary direction and transport of the transverse derivative. -/
namespace ThreeCubesResearch.Stride

variable {m k : ℕ} {b c u r s z : ℤ}

theorem Deep.delta (t : Deep m (b-u^2)) (v : Deep m (c-2*u^3)) :
    Deep m (c^2-4*b^3) := by
  rw [show c^2-4*b^3 = (c+2*u^3)*(c-2*u^3)-4*(b^2+b*u^2+u^4)*(b-u^2) by ring]
  exact (v.mul_left _).sub (t.mul_left _)

theorem Deep.slope (t : Deep m (b-u^2)) (v : Deep m (c-2*u^3))
    (w : Deep m (s-3*u*r-z)) :
    Deep m ((2*c*s-12*b^2*r)-2*c*z) := by
  rw [show 2*c*s-12*b^2*r-2*c*z =
      2*c*(s-3*u*r-z)+6*r*u*(c-2*u^3)-12*r*(b+u^2)*(b-u^2) by ring]
  exact ((w.mul_left _).add (v.mul_left _)).sub (t.mul_left _)

theorem Deep.third (v : Deep m (0-2*u^3)) (l : 3*k+1 ≤ m) : Deep k u := by
  have d : Deep m (2*u^3) := by simpa [Deep] using v
  have e : Deep (k*3) (u^3) := d.cancel (show Bits 1 2 by norm_num [Bits]) (by decide) (by omega)
  unfold Deep at *
  rw [pow_mul] at e
  exact (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : (3:ℕ) ≠ 0)).mp e

theorem Deep.move {a b : ℤ} (d : Deep m (a-b)) (e : Deep m b) : Deep m a :=
  by simpa using d.add e

theorem Deep.move' {a b : ℤ} (d : Deep m (a-b)) (e : Deep m a) : Deep m b :=
  by simpa using e.sub d

theorem depressed {f g h c r s t x : ℤ}
    (p : Deep m (f*x^3+3*g*x^2+3*h*x+c)) (q : Deep m (f*x^2+2*g*x+h)) :
    Deep m (g^2-f*h-(f*x+g)^2) ∧
    Deep m (f^2*c-3*f*g*h+2*g^3-2*(f*x+g)^3) ∧
    Deep m ((f^2*t-3*f*(r*h+g*s)+6*g^2*r)-3*(f*x+g)*(2*g*r-f*s)-
      f^2*(3*r*x^2+3*s*x+t)) := by
  refine ⟨?_,?_,?_⟩
  · rw [show g^2-f*h-(f*x+g)^2= -f*(f*x^2+2*g*x+h) by ring]
    exact q.mul_left _
  · rw [show f^2*c-3*f*g*h+2*g^3-2*(f*x+g)^3 =
        f^2*(f*x^3+3*g*x^2+3*h*x+c)-3*f*(f*x+g)*(f*x^2+2*g*x+h) by ring]
    exact (p.mul_left _).sub (q.mul_left _)
  · rw [show (f^2*t-3*f*(r*h+g*s)+6*g^2*r)-3*(f*x+g)*(2*g*r-f*s)-
      f^2*(3*r*x^2+3*s*x+t)= -3*r*f*(f*x^2+2*g*x+h) by ring]
    exact q.mul_left _

#print axioms Deep.third
#print axioms Deep.slope
#print axioms depressed

end ThreeCubesResearch.Stride
