import Dec26MAContact

/-! One branch of the contact equation moves an integral third
coordinate and a rational pair. A degree-seven specialization clears
a denominator two at infinitely many signed levels of valuation one
at three. -/
namespace ThreeCubesResearch.NormPell.Trip

section Algebra
variable {F : Type*} [CommRing F]

def denom (n a s w : F) := 3*n*s^2+(5*n-4*a^3)*w^2
def sumNum (n s w : F) := 3*n*s*(s^2+3*w^2)
def diffNum (n a s w : F) :=
  w*(9*a^3*n*s^2+(11*a^3*n-8*a^6-8*n^2)*w^2)
def thirdNum (n a s w : F) := n*(3*a^3*s^2+(5*a^3-4*n)*w^2)

theorem plane (n a s w : F) :
    s*thirdNum n a s w + (n-a^3)*sumNum n s w=n*s*denom n a s w := by
  unfold denom sumNum thirdNum
  ring

theorem slope (n a s w : F) :
    s*diffNum n a s w=w*((a^3-2*n)*sumNum n s w+2*(a^3+n)*s*denom n a s w) := by
  unfold denom sumNum diffNum
  ring

theorem ratio (n a s w : F) :
    denom n a s w=3*n*(s^2+3*w^2)-4*(a^3+n)*w^2 := by
  unfold denom
  ring

theorem level {n a s w : F} (hn : 4*(n-a^3)=s*(s^2+3*w^2)) :
    3*a^6*(sumNum n s w)^3 + sumNum n s w*(diffNum n a s w)^2+
      12*(thirdNum n a s w)^3=12*n*a^6*(denom n a s w)^3 := by
  unfold sumNum diffNum thirdNum denom
  linear_combination -3*n*(64*a^12*w^6-144*a^9*n*s^2*w^4-176*a^9*n*w^6+
    27*a^6*n^2*s^6+243*a^6*n^2*s^4*w^2+441*a^6*n^2*s^2*w^4+
    249*a^6*n^2*w^6-144*a^3*n^3*s^2*w^4-176*a^3*n^3*w^6+64*n^4*w^6)*hn

end Algebra

def base (k : ℤ) := 3*(81*k^2+8)
def scale (k : ℤ) := 10935*k^4+2088*k^2+128
def sOut (k : ℤ) := 4*(81*k^2+8)*(243*k^2+16)
def wAux (k : ℤ) := 177147*k^6+26973*k^4-168*k^2-128
def wOut (k : ℤ) := -9*k*wAux k
def zOut (k : ℤ) := -(81*k^2+8)*(6561*k^4+378*k^2-32)

theorem input (k : ℤ) :
    (4+9*k)^3+(4-9*k)^3+4^3=8*base k := by
  unfold base
  ring

theorem specialization (k : ℤ) :
    denom (base k) 2 4 (9*k)=9*scale k ∧
    sumNum (base k) 4 (9*k)=9*sOut k ∧
    diffNum (base k) 2 4 (9*k)=216*wOut k ∧
    thirdNum (base k) 2 4 (9*k)=36*zOut k := by
  unfold denom sumNum diffNum thirdNum base scale sOut wOut wAux zOut
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem output (k : ℤ) :
    sOut k^3+3*sOut k*wOut k^2+4*zOut k^3=4*base k*scale k^3 := by
  unfold sOut wOut wAux zOut base scale
  ring

theorem represented (k : ℤ) :
    SumOfThreeCubes.IsSumOfThreeCubes (base k*scale k^3) := by
  have he : (2:ℤ)∣wAux k := by
    obtain ⟨t,ht | ht⟩ := Int.even_or_odd' k
    · rw [ht]
      exact ⟨5668704*t^6+215784*t^4-336*t^2-64,by unfold wAux;ring⟩
    · rw [ht]
      exact ⟨88573*(2*t+1)^6+13486*(2*t+1)^4-84*(2*t+1)^2-64+
          (2*t+1)^4*(2*t^2+2*t+1),by unfold wAux;ring⟩
  obtain ⟨z,hz⟩ := dvd_mul_of_dvd_right he (-9*k)
  let d := 2*(81*k^2+8)*(243*k^2+16)
  have hd : sOut k=2*d := by unfold sOut d;ring
  have hw : wOut k=2*z := hz
  have heq := output k
  rw [hd,hw] at heq
  refine ⟨d+z,d-z,zOut k,?_⟩
  apply mul_left_cancel₀ (by decide : (4:ℤ)≠0)
  linear_combination -heq

#print axioms plane
#print axioms slope
#print axioms level
#print axioms input
#print axioms specialization
#print axioms output
#print axioms represented
end ThreeCubesResearch.NormPell.Trip
