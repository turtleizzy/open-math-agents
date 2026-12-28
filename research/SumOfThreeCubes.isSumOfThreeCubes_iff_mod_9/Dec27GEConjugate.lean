import Dec27GEScale

/-! Conjugating the second substitution in the trace construction. -/

namespace ThreeCubesResearch.Dec27GE.Conjugate
open Scale

def U (v : ℤ) := 36^3*v
def A (v : ℤ) := 12*(54*U v-11)
def B (v : ℤ) := 4347*U v-827
def G (v : ℤ) := A v+B v*Scale.P (U v)
def J (v : ℤ) := v*B v*(3*A v^2+B v*Scale.P (U v)*(3*A v+B v*Scale.P (U v)))
def D (v : ℤ) :=
  1368992016*U v^6-1147755096*U v^5+358796304*U v^4-
    49465620*U v^3+2487907*U v^2+528035*864*v+1
def S (v : ℤ) := D v+(54*v*A v^3-10)*v*B v^2*(3*A v+B v*Scale.P (U v))+27*J v^2

theorem expand (v : ℤ) :
    G v=161*27^2*U v^3-2437*27*U v^2+13265*U v-959 := by
  unfold G A B Scale.P
  ring

private theorem base (v : ℤ) :
    Scale.P (v*A v^3)+v*B v*3*A v^2*Scale.P (U v)*(54*v*A v^3-10)
      = Scale.P (U v)^2*D v := by
  unfold A B D Scale.P U
  ring

theorem second (v : ℤ) : Scale.P (v*G v^3)=Scale.P (U v)^2*S v := by
  have e : v*G v^3=v*A v^3+Scale.P (U v)*J v := by unfold G J;ring
  have j : J v=v*B v*3*A v^2+v*B v^2*Scale.P (U v)*(3*A v+B v*Scale.P (U v)) := by
    unfold J
    ring
  have h (t i : ℤ) : Scale.P (t+i)=Scale.P t+(54*t-10)*i+27*i^2 := by
    unfold Scale.P
    ring
  rw [e,h]
  unfold S
  linear_combination base v+Scale.P (U v)*(54*v*A v^3-10)*j

theorem row {n m v j w r : ℤ} (hv : v=m^3*n^2) (hj : j=m*G v)
    (hw : w=n^2*j^3) (hr : n*S v=3*r) :
    n=(n*j*(4-27*w))^3+3*r*((27*w-1)*Scale.P (U v))^2 := by
  have hw' : w=v*(G v)^3 := by rw [hw,hj];linear_combination -(G v)^3*hv
  have e := Scale.first n j
  rw [← hw,show Scale.P w=(Scale.P (U v))^2*S v by rw [hw',second]] at e
  linear_combination e+((27*w-1)*Scale.P (U v))^2*hr

theorem lift {n z c r a i : ℤ} (e : n=z^3+3*r*c^2)
    (hd : a∣c) (h : i^2=(2*z-a*r)^2+4*a*(c/a)^2) :
    ∃ x y w : ℤ, x^3+y^3+w^3=n := by
  apply Scale.opposite (n:=n) (z:=z) (r:=a*r) (u:=a*(c/a)^2) (i:=i)
  · have u : c=a*(c/a) := (Int.mul_ediv_cancel' hd).symm
    calc
      n = z^3+3*r*c^2 := e
      _ = z^3+3*r*(a*(c/a))^2 := by
        exact congrArg (fun t : ℤ => z^3+3*r*t^2) u
      _ = z^3+3*(a*r)*(a*(c/a)^2) := by ring
  · linear_combination h

#print axioms expand
#print axioms second
#print axioms row
#print axioms lift

end ThreeCubesResearch.Dec27GE.Conjugate
