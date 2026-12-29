import Dec29QuadLiftEndpoints

/-! Taylor correction preserves both residue classes and the squared modulus. -/
namespace ThreeCubesResearch.QuadLift

open Stride Splice

variable {n q D E G B a b r s : ℤ} {A R T U V : Vec}

theorem tangent_sum (u : q∣polar U T) (v : q∣polar V T) :
    q∣polar (mix r s U V) T := by
  rw [mix_polar]
  exact dvd_add (dvd_mul_of_dvd_right u r) (dvd_mul_of_dvd_right v s)

theorem preserved (x : q^2∣cube T-n) (y : q∣polar U T) :
    q^2∣cube (mix 1 q T U)-n := by
  obtain ⟨j,h⟩ := x
  obtain ⟨k,g⟩ := y
  refine ⟨j+3*k+3*polar T U+q*cube U,?_⟩
  linear_combination Splice.binomial 0 1 q 0 0 T U + h + 3*q*g

theorem preserves {m : ℤ} (d : m∣q) (g : Same m (D • T) A) :
    Same m (D • mix 1 q T U) A := by
  intro i
  apply Int.ModEq.trans _ (g i)
  apply Int.modEq_iff_dvd.mpr
  change m∣D*T i-D*(1*T i+q*U i)
  rw [show D*T i-D*(1*T i+q*U i)=q*(-D*U i) by ring]
  exact dvd_mul_of_dvd_left d _

theorem two_places (u : Weights D E G B a b) (dg : IsCoprime D G) (be : IsCoprime B E)
    (bg : IsCoprime B G) (x : polar U A=0) (y : B∣polar U R) :
    G*B ∣ polar U (mix a b A R) :=
  bg.symm.mul_dvd (congr_tangent (at_start u A R) dg.symm (by rw [x];exact dvd_zero _))
    (congr_tangent (at_stop u A R) be y)

#print axioms tangent_sum
#print axioms preserved
#print axioms preserves
#print axioms two_places

end ThreeCubesResearch.QuadLift
