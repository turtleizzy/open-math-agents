import Dec27GECyclicGap
import Mathlib.RingTheory.Int.Basic

/-! A chord of two quotient points can give a primitive point
after a further cube is removed from the common content. -/

namespace ThreeCubesResearch.Dec27GE.Gap

theorem chord_disc {l h b d e f j : ℤ}
    (x : d^2+27*j^2=4*(l^3*h)) (y : e^2+27*f^2=4*(l^3*h))
    (p : 27*j*f-d*e=2*l^3*b) :
    (e*h+d*b)^2 = 4*(l*h)^3 - 27*(f*h-j*b)^2 := by
  linear_combination h^2*y + b^2*x - 2*h*b*p

theorem chord_real {l h b d e f j : ℤ} (nz : l ≠ 0)
    (x : d^2+27*j^2=4*(l^3*h)) (y : e^2+27*f^2=4*(l^3*h))
    (p : 27*j*f-d*e=2*l^3*b) :
    e*(e*h+d*b)-27*f*(f*h-j*b) = -h*(d^2-27*j^2) := by
  apply mul_left_cancel₀ (show 4*l^3 ≠ 0 by exact mul_ne_zero (by decide) (pow_ne_zero _ nz))
  linear_combination -(d^2-27*j^2)*y-(e^2-27*f^2)*x-2*(e*d+27*j*f)*p

theorem chord_coprime {l h b d e f j : ℤ} (nz : l ≠ 0)
    (x : d^2+27*j^2=4*(l^3*h)) (y : e^2+27*f^2=4*(l^3*h))
    (p : 27*j*f-d*e=2*l^3*b)
    (cp : IsCoprime (l^3*h) (6*d)) (cb : IsCoprime h b) :
    IsCoprime (l*h) (f*h-j*b) := by
  apply Int.isCoprime_iff_nat_coprime.mpr
  apply Nat.coprime_of_dvd
  intro q hq hm hg
  have qr := Nat.prime_iff_prime_int.mp hq
  have qm : (q:ℤ) ∣ l*h := Int.natAbs_dvd_natAbs.mp (by simpa using hm)
  have qg : (q:ℤ) ∣ f*h-j*b := Int.natAbs_dvd_natAbs.mp (by simpa using hg)
  have qM : (q:ℤ) ∣ l^3*h := qm.trans ⟨l^2,by ring⟩
  have qT : (q:ℤ) ∣ e*h+d*b := by
    apply qr.dvd_of_dvd_pow (n:=2)
    rw [chord_disc x y p]
    exact dvd_sub (dvd_mul_of_dvd_right (dvd_pow qm (by decide : 3≠0)) _)
      (dvd_mul_of_dvd_right (dvd_pow qg (by decide : 2≠0)) _)
  have qd : ¬ (q:ℤ) ∣ d :=
    fun hq' => qr.not_isUnit (cp.isUnit_of_dvd' qM (dvd_mul_of_dvd_right hq' _))
  have q2 : ¬ (q:ℤ) ∣ 2 :=
    fun hq' => qr.not_isUnit (cp.isUnit_of_dvd' qM (hq'.trans ⟨3*d,by ring⟩))
  have qh : (q:ℤ) ∣ h := by
    have eq : 2*d^2*h=4*h*(l^3*h)-e*(e*h+d*b)+27*f*(f*h-j*b) := by
      linear_combination chord_real nz x y p + h*x
    have d0 : (q:ℤ) ∣ 2*d^2*h := by
      rw [eq]
      exact dvd_add (dvd_sub (dvd_mul_of_dvd_right qM _) (dvd_mul_of_dvd_right qT _))
        (dvd_mul_of_dvd_right qg _)
    exact (qr.dvd_or_dvd d0).resolve_left
      (fun dv => qd (qr.dvd_of_dvd_pow ((qr.dvd_or_dvd dv).resolve_left q2)))
  have qb : (q:ℤ) ∣ b := by
    have db : (q:ℤ) ∣ d*b := by
      rw [show d*b=(e*h+d*b)-e*h by ring]
      exact dvd_sub qT (dvd_mul_of_dvd_right qh _)
    exact (qr.dvd_or_dvd db).resolve_left qd
  exact qr.not_isUnit (cb.isUnit_of_dvd' qh qb)

theorem chord_lift {l h b d e f j s u v n : ℤ} (nz : l ≠ 0)
    (x : d^2+27*j^2=4*(l^3*h)) (y : e^2+27*f^2=4*(l^3*h))
    (p : 27*j*f-d*e=2*l^3*b)
    (cp : IsCoprime (l^3*h) (6*d)) (cb : IsCoprime h b)
    (total : 6*s=(u^2+v^2)*d+u*v*e)
    (level : 9*n=s^3+d*u^2*v^2*l^3*((u^2+v^2)*h-u*v*b)) :
    ∃ X Y Z : ℤ, X^3+Y^3+Z^3=n := by
  apply to_sum
  refine ⟨s,u*v*l,l*h,f*h-j*b,e*h+d*b,?_,chord_disc x y p,
    chord_coprime nz x y p cp cb,?_⟩
  · linear_combination level - u^2*v^2*l^3*h*total
  · intro dv
    have d3 : (3:ℤ) ∣ l^3*h := dv.trans ⟨l^2,by ring⟩
    exact (Int.prime_three.not_isUnit (cp.isUnit_of_dvd' d3 ⟨2*d,by ring⟩)).elim

theorem chord_example :
    ∃ X Y Z : ℤ, X^3+Y^3+Z^3=2772691064 := by
  exact chord_lift (l:=7) (h:=13) (b:=1) (d:=31) (e:=-131) (f:=-5) (j:=25)
    (s:=-274) (u:=10) (v:=4) (by decide) (by decide) (by decide) (by decide)
    (by rw [Int.isCoprime_iff_nat_coprime]; decide)
    (by rw [Int.isCoprime_iff_nat_coprime]; decide) (by decide) (by decide)

#print axioms chord_coprime
#print axioms chord_lift
#print axioms chord_example

end ThreeCubesResearch.Dec27GE.Gap
