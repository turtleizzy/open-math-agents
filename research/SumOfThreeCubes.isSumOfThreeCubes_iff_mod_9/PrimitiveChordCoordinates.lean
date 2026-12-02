import FinitePrimeChords
import CloseChordContent

/-! Clearing a primitive line direction directly from the two endpoints
keeps the factor at three. A single integer polar controls all remaining
primes outside the two endpoint denominators. -/
namespace ThreeCubesResearch.PrimitiveChordCoordinates
open CubicPath CubeDescentFamily FinitePrimeChords SumOfThreeCubes

private theorem raw {m d e g : ℤ} {P Q V : Vector} (hp : total P=m*d^3) (hq : total Q=m*e^3)
    (diff : ∀i,e*P i-d*Q i=g*V i) (i : Fin 4) :
    3*d^2*e^2*chord m (pack P d) (pack Q e) i =
      g^3*(e*total V*pack P d i+(g*total V-3*e*polar V P)*pack V 0 i) := by
  have step := CloseChordContent.identity (P:=pack P d) (Q:=pack Q e) (m:=m) hp hq i
  have eq : ∀j,CloseChordContent.cross (pack P d) (pack Q e) j=g*pack V 0 j := by
    intro j
    fin_cases j
    · exact diff 0
    · exact diff 1
    · exact diff 2
    · simp [CloseChordContent.cross,pack,mul_comm]
  simp only [CloseChordContent.total,CloseChordContent.quad,eq] at step
  change 3*d^2*e^2*chord m (pack P d) (pack Q e) i =
    e*((g*V 0)^3+(g*V 1)^3+(g*V 2)^3)*pack P d i+
    ((g*V 0)^3+(g*V 1)^3+(g*V 2)^3-3*e*(P 0*(g*V 0)^2+P 1*(g*V 1)^2+P 2*(g*V 2)^2))*
      (g*pack V 0 i) at step
  rw [step]
  dsimp only [total,polar]
  ring

theorem coordinates {m d e g : ℤ} {P Q V : Vector} (dn : d≠0) (en : e≠0) (gn : g≠0)
    (cop : IsCoprime g (d*e)) (hp : total P=m*d^3) (hq : total Q=m*e^3)
    (diff : ∀i,e*P i-d*Q i=g*V i) :
    ∃A : Point ℤ,(∀i,3*chord m (pack P d) (pack Q e) i=g^3*A i) ∧
      On m A ∧ total V=d*e*A 3 ∧
      ∀i : Fin 3,d^2*e*A i.castSucc=d*e*A 3*P i+(g*d*A 3-3*polar V P)*V i := by
  let W := chord m (pack P d) (pack Q e)
  have unit : IsCoprime (g^3) (d^2*e^2) := by rw [←mul_pow];exact cop.pow_left.pow_right
  have divs (i : Fin 4) : g^3∣3*W i := by
    apply unit.dvd_of_dvd_mul_left
    refine ⟨e*total V*pack P d i+(g*total V-3*e*polar V P)*pack V 0 i,?_⟩
    calc d^2*e^2*(3*W i) = 3*d^2*e^2*W i := by ring
         _ = _ := raw hp hq diff i
  choose A hA using divs
  have eqW : On m W := chord_on hp hq
  have newOn : On m A := by
    apply mul_left_cancel₀ (pow_ne_zero 3 (pow_ne_zero 3 gn))
    change (g^3)^3*(A 0^3+A 1^3+A 2^3)=(g^3)^3*(m*A 3^3)
    calc _ = (g^3*A 0)^3+(g^3*A 1)^3+(g^3*A 2)^3 := by ring
         _ = m*(g^3*A 3)^3 := by
           simp only [←hA]
           dsimp [On] at eqW
           linear_combination 27*eqW
         _ = _ := by ring
  have divided (i : Fin 4) : d^2*e^2*A i =
      e*total V*pack P d i+(g*total V-3*e*polar V P)*pack V 0 i := by
    apply mul_left_cancel₀ (pow_ne_zero 3 gn)
    have h := raw hp hq diff i
    change 3*d^2*e^2*W i=_ at h
    linear_combination h-d^2*e^2*hA i
  have last := divided 3
  change d^2*e^2*A 3=e*total V*d+(g*total V-3*e*polar V P)*0 at last
  have fv : total V=d*e*A 3 := by
    apply mul_left_cancel₀ (mul_ne_zero dn en)
    linear_combination -last
  refine ⟨A,hA,newOn,fv,?_⟩
  intro i
  have h := divided i.castSucc
  have pv (v : Vector) (a : ℤ) : pack v a i.castSucc=v i := by fin_cases i <;> rfl
  rw [pv,pv,fv] at h
  apply mul_left_cancel₀ en
  linear_combination h

theorem polar_divisor {d e g k : ℤ} {P V : Vector} {A : Point ℤ}
    (prim : PrimitiveDirection V)
    (ks : k∣A 3) (cop : IsCoprime k (d^2*e))
    (coords : ∀i : Fin 3,d^2*e*A i.castSucc=d*e*A 3*P i+(g*d*A 3-3*polar V P)*V i) :
    (k∣3*polar V P) ↔ (∀i : Fin 3,k∣A i.castSucc) := by
  have angle (i : Fin 3) : k∣d^2*e*A i.castSucc+3*polar V P*V i := by
    apply ks.trans
    refine ⟨d*e*P i+g*d*V i,?_⟩
    rw [coords i];ring
  constructor
  · intro h i
    exact cop.dvd_of_dvd_mul_left ((dvd_add_left (dvd_mul_of_dvd_left h _)).mp (angle i))
  · intro h
    have all (i : Fin 3) : k∣3*polar V P*V i :=
      (dvd_add_right (dvd_mul_of_dvd_right (h i) _)).mp (angle i)
    obtain ⟨a,b,c,eq⟩ := prim
    obtain ⟨x,hx⟩ := all 0
    obtain ⟨y,hy⟩ := all 1
    obtain ⟨z,hz⟩ := all 2
    refine ⟨a*x+b*y+c*z,?_⟩
    linear_combination a*hx+b*hy+c*hz-3*polar V P*eq

theorem integral {m : ℤ} {A : Point ℤ} (on : On m A) (nz : A 3≠0)
    (clear : ∀i : Fin 3,A 3∣A i.castSucc) : IsSumOfThreeCubes m := by
  obtain ⟨x,ex⟩ := clear 0
  obtain ⟨y,ey⟩ := clear 1
  obtain ⟨z,ez⟩ := clear 2
  change A 0=A 3*x at ex
  change A 1=A 3*y at ey
  change A 2=A 3*z at ez
  refine ⟨x,y,z,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 3 nz)
  dsimp [On] at on
  rw [ex,ey,ez] at on
  linear_combination -on

#print axioms integral
#print axioms coordinates
#print axioms polar_divisor
end ThreeCubesResearch.PrimitiveChordCoordinates
