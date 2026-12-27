import Dec26GUProduct

/-! A rational product map.  The first input is on a sum of two cubes,
the second on a quartic with a rational point.  In fact it suffices to
balance the errors of the two equations. -/

namespace ThreeCubesResearch.GUMap

variable {R : Type*} [CommRing R]

def quartic (n u b Y : R) : R :=
  Y^2 + 3*(n-u*b^2)^2 - 4*(n-b^3)*(n-u^2*b)
def G (n p b Y : R) : R := 2*(Y^3-(n-b^3)^2*p^3)
def F (n p u b Y : R) : R := G n p b Y-3*Y^2*(Y+u*b^2-n)
def D (n p u b Y : R) : R := G n p b Y-3*p^3*(n-b^3)*(Y+u*b^2-n)
def Z (n p u b Y : R) : R := b*D n p u b Y+(u-b)*G n p b Y

theorem conversion (n u b Y : R) :
    quartic n u b Y = Y^2-(n-u*b^2)^2+4*n*b*(b-u)^2 := by
  unfold quartic
  ring

private theorem expand (n u b p q Y g t : R) :
    (p*(g-Y^2*t))^3+(q*g)^3+(u*g-b*(n-b^3)*p^3*t)^3-n*(g-(n-b^3)*p^3*t)^3 =
      g^3*(p^3+q^3+u^3-n) - 3*t*p^3*g^2*(Y^2-(n-b^3)*(n-u^2*b)) +
      p^3*t^2*(3*g*(Y^4-p^3*(n-b^3)^2*(n-u*b^2))-t*(Y^6-p^6*(n-b^3)^4)) := by
  ring

private theorem cancel (Y A E : R) :
    4*(3*(2*(Y^3-E))*(Y^4-E*A)-3*(Y-A)*(Y^6-E^2)) =
      3*(Y+A)*(2*(Y^3-E))^2 := by
  ring

theorem identity (n u b p q Y : R) :
    4*((p*F n p u b Y)^3+(q*G n p b Y)^3+(Z n p u b Y)^3-n*(D n p u b Y)^3) =
      (G n p b Y)^2*(4*(G n p b Y)*(p^3+q^3+u^3-n) -
        9*p^3*(Y+u*b^2-n)*quartic n u b Y) := by
  let T := 3*(Y-(n-u*b^2))
  have hF : F n p u b Y=G n p b Y-Y^2*T := by unfold F T; ring
  have hD : D n p u b Y=G n p b Y-(n-b^3)*p^3*T := by unfold D T; ring
  have hZ : Z n p u b Y=u*G n p b Y-b*(n-b^3)*p^3*T := by
    unfold Z
    rw [hD]
    ring
  have h : 4*(3*(G n p b Y)*(Y^4-p^3*(n-b^3)^2*(n-u*b^2))-
      T*(Y^6-p^6*(n-b^3)^4)) = 3*(Y+(n-u*b^2))*(G n p b Y)^2 := by
    unfold G T
    convert cancel Y (n-u*b^2) (p^3*(n-b^3)^2) using 1 <;> ring
  rw [hF,hZ,hD,expand]
  unfold quartic T at *
  linear_combination p^3*(3*(Y-(n-u*b^2)))^2*h

structure Input (n u b p q Y : ℚ) : Prop where
  first : p^3+q^3+u^3=n
  second : quartic n u b Y=0
  regular : D n p u b Y≠0

variable {n u b p q Y : ℚ}

theorem balanced {x y z : ℚ}
    (balance : 4*(G n p b Y)*(p^3+q^3+u^3-n) =
      9*p^3*(Y+u*b^2-n)*quartic n u b Y)
    (nd : D n p u b Y≠0)
    (hx : x * D n p u b Y=p*F n p u b Y)
    (hy : y * D n p u b Y=q*G n p b Y)
    (hz : z * D n p u b Y=Z n p u b Y) :
    x^3+y^3+z^3=n := by
  have h := identity n u b p q Y
  rw [balance,sub_self,mul_zero,←hx,←hy,←hz] at h
  apply mul_left_cancel₀ (show 4*(D n p u b Y)^3≠0 from
    mul_ne_zero (by norm_num) (pow_ne_zero 3 nd))
  linear_combination h

theorem Input.map (h : Input n u b p q Y) {x y z : ℚ}
    (hx : x * D n p u b Y=p*F n p u b Y)
    (hy : y * D n p u b Y=q*G n p b Y)
    (hz : z * D n p u b Y=Z n p u b Y) :
    x^3+y^3+z^3=n := by
  exact balanced (by rw [h.first,h.second,sub_self,mul_zero,mul_zero]) h.regular hx hy hz

theorem integral {m x y z : ℤ} (h : Input m u b p q Y)
    (hx : (x:ℚ) * D (m:ℚ) p u b Y=p*F (m:ℚ) p u b Y)
    (hy : (y:ℚ) * D (m:ℚ) p u b Y=q*G (m:ℚ) p b Y)
    (hz : (z:ℚ) * D (m:ℚ) p u b Y=Z (m:ℚ) p u b Y) :
    x^3+y^3+z^3=m := by
  exact_mod_cast h.map hx hy hz

theorem cleared : (1045:ℤ)^3+(-1036)^3+(-308)^3=13357 := by
  apply integral (u:=11/2) (b:=0) (p:=19) (q:=37/2) (Y:= -13357)
  · constructor <;> norm_num [quartic,D,G]
  all_goals norm_num [D,G,F,Z]

#print axioms identity
#print axioms integral
#print axioms cleared

end ThreeCubesResearch.GUMap
