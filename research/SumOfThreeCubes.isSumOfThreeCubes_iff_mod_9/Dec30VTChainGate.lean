import Dec30VTChain

/-! A necessary congruence for two successive integral substitutions. -/
namespace ThreeCubesResearch.VT.Curve

set_option maxHeartbeats 2400000

variable {w a b c d s e r f g u v : ℤ}

theorem ratio (h : w%9=4) (q : a*b*c=d^3) (i : d%9=1)
    (t : Target w (a*f*g*u^2) (b*f^2*u*v) (c*g^2*v^2)) :
    4*b*f≡g [ZMOD 9] := by
  have j : 9∣b*f^2*u*v-1 := by have := t.unit h;omega
  have l : 9∣d-1 := by omega
  have z : (d*f*g*u*v)%9=4 :=
    t.product h (by linear_combination f^3*g^3*u^3*v^3*q)
  obtain ⟨k,kp⟩ := j
  obtain ⟨y,yp⟩ := l
  obtain ⟨x,xp⟩ : 9∣d*f*g*u*v-4 := by omega
  apply Int.modEq_of_dvd
  exact ⟨x*b*f-y*g-k*d*g,by linear_combination b*f*xp-g*yp-d*g*kp⟩

def delta (w a b c s : ℤ) :=
  a*(4*b)+b+c*(4*b)^2-3*w*(s*(4*b))^2

theorem eliminate (j : 3∣a+2*c*(4*b)) (k : IsCoprime f 3)
    (i : a*f*g+b*f^2+c*g^2=3*w)
    (l : 4*b*f≡g [ZMOD 9]) (p : (s*g)^2%9=1) : 27∣delta w a b c s := by
  obtain ⟨x,r⟩ := Int.modEq_iff_dvd.mp l
  have u : (s*(4*b)*f)^2≡1 [ZMOD 9] := by
    rw [mul_assoc]
    exact ((l.mul_left s).pow 2).trans p
  obtain ⟨y,m⟩ := Int.modEq_iff_dvd.mp u.symm
  obtain ⟨z,gz⟩ := j
  have d : 27∣f^2*delta w a b c s := by
    rw [show g=4*b*f+9*x by linarith] at i
    unfold delta
    exact ⟨-x*f*z-3*c*x^2-w*y,by linear_combination i-9*x*f*gz-3*w*m⟩
  have a' : IsCoprime 27 (f^2) := by
    rw [show (27:ℤ)=3^3 by decide]
    exact k.symm.pow
  exact a'.dvd_of_dvd_mul_left d

theorem required (h : w%9=4) (q : a*b*c=d^3) (i : d%9=1)
    (j : 3∣a+2*c*(4*b))
    (t : a=s*e*r^3) (l : s∣c^2) (m : e∣b^2) (z : r≠0)
    (k : Chain w a b c) : 27∣delta w a b c s := by
  obtain ⟨f,g,u,v,o,y⟩ := k
  have a' := (y.unit h).1
  obtain ⟨x,bx⟩ : 3∣a*f*g*u^2-1 := by omega
  have b' : IsCoprime f 3 := ⟨a*g*u^2,-x,by linear_combination bx⟩
  have w' : (s*g)%9≠0 := by
    intro s'
    have b : 3∣s*g := by omega
    obtain ⟨i,p⟩ := b
    have c : 3∣a*f*g*u^2 := by
      rw [t]
      exact ⟨i*e*r^3*f*u^2,by linear_combination e*r^3*f*u^2*p⟩
    omega
  have e' : (s*g)^2%9=1 := by
    rcases cube_res (extract y t l m z) with l|l|l
    · contradiction
    · rw [sq,Int.mul_emod,l];decide
    rw [sq,Int.mul_emod,l];decide
  exact eliminate j b' o (ratio h q i y) e'

#print axioms ratio
#print axioms eliminate
#print axioms required

end ThreeCubesResearch.VT.Curve
