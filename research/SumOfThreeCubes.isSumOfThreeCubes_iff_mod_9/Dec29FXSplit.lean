import Dec29FXPencil

/-!
The triple-root Schur chart, the obstruction to nonzero squares
staying in the orthogonal space, and the dyadic line coordinate.
-/

namespace ThreeCubesResearch.FX.Split

open Matrix ThreeCubesResearch.FX.Witt ThreeCubesResearch.FX.Pencil
  ThreeCubesResearch.FX.Gauss

variable {R : Type*} [CommRing R]

theorem schur (x y c d e f g h l r : R) :
    c*(!![x-r,y,c;d,e-r,f;g,h,l-r] : Mat R).det =
      (c*d-f*(x-r))*(c*h-y*(l-r)) -
      (c*(e-r)-f*y)*(c*g-(x-r)*(l-r)) := by
  simp [det_fin_three]
  ring

theorem chart (x y c d e f g h l r z b : R) (hc : IsUnit c)
    (hr : c*(e-r)=f*y) (hz : c*z=c*d-f*(x-r))
    (hb : b=c*h-y*(l-r)) :
    (!![x-r,y,c;d,e-r,f;g,h,l-r] : Mat R).det = z*b := by
  apply hc.mul_left_cancel
  rw [schur,hr,sub_self,zero_mul,sub_zero,← hz,← hb,mul_assoc]

theorem square_trace (x y : Tri R) :
    (M x*M x*M y).trace = 3*(x.1^2*y.1 + x.2.1^2*y.2.1 + x.2.2^2*y.2.2) := by
  simp [M,A,trace_fin_three]
  ring

theorem square_outside {K : Type*} [Field K] (h3 : (3 : K) ≠ 0)
    (x : Tri K) (h : ∀ y, (M x*M x*M y).trace = 0) :
    x=0 := by
  have h₁ := h (1,0,0)
  have h₂ := h (0,1,0)
  have h₃ := h (0,0,1)
  simp [square_trace,h3] at h₁ h₂ h₃
  exact Prod.ext h₁ (Prod.ext h₂ h₃)

theorem nilpotent_modify (T : Mat R) (t : R) (h : T*T*T=0) :
    (T-t • (T*T))*(T-t • (T*T)) = T*T := by
  have h' : T*(T*T)=0 := by rw [← mul_assoc,h]
  have h'' : T*T*(T*T)=0 := by rw [← mul_assoc,h,zero_mul]
  simp only [mul_sub,sub_mul,smul_mul_assoc,mul_smul_comm,h,h',h'',
    smul_zero,sub_zero,sub_self]

theorem corner_square {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (a b c d f : K) (ht : a+f=0) (hs : a^2+f^2=0) :
    let T : Mat K := !![a,b,c;0,0,d;0,0,f]
    T*T = (b*d) • (!![0,0,1;0,0,0;0,0,0] : Mat K) := by
  have ha : 2*a^2=0 := by linear_combination hs+(a-f)*ht
  have ha' : a=0 := by simpa [h2] using ha
  subst a
  simp at ht
  subst f
  ext i j
  fin_cases i <;> fin_cases j <;> simp

def den (z : R) : R := 1+z+z^2
def num (u v w z : R) : R := u+(u+v-w)*z+v*z^2

theorem dyadic_fiber (r z : R) :
    F (r+1,r-1-z,r+z)=3*(r*(r^2+2)-(1-2*r)*z*(1+z)) := by
  simp [F]
  ring

theorem dyadic_line (u v w z : R) :
    dot (conic (1,-1-z,z)) (u,v,w) = -num u v w z ∧
    s (conic (1,-1-z,z)) = -den z := by
  simp [conic,dot,s,num,den]
  constructor <;> ring

theorem dyadic_shift (u v w t : R) :
    num u v w (4*t) - u*den (4*t) =
      4*((v-w)*t+4*(v-u)*t^2) := by
  simp [num,den]
  ring

theorem dyadic_derivative (u v w t : R) :
    (u+v-w+2*v*t)*den t-(1+2*t)*num u v w t =
      (v-w)+2*(v-u)*t+(w-u)*t^2 := by
  simp [num,den]
  ring

theorem dyadic_double (u v w t z r : R) (ht : num u v w t=r*den t)
    (hd : u+v-w+2*v*t=r*(1+2*t)) :
    num u v w z-r*den z=(v-r)*(z-t)^2 := by
  simp only [num,den] at *
  linear_combination ht+(z-t)*hd

#print axioms schur
#print axioms chart
#print axioms square_trace
#print axioms square_outside
#print axioms nilpotent_modify
#print axioms corner_square
#print axioms dyadic_fiber
#print axioms dyadic_line
#print axioms dyadic_shift
#print axioms dyadic_derivative
#print axioms dyadic_double

end ThreeCubesResearch.FX.Split
