import Dec28SkewRoot

/-! A divisibility constraint on the inner parameter over the full split part. -/
namespace ThreeCubesResearch.CubicBalance

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer

variable {n k e C D Y d r : ℤ} {U : Vec ℤ} {T V : Eis}
open CRSplit
variable {u : ℤ}

theorem Frame.residues (f : Frame n k C D e) :
    e*C ≡ 9*k*n [ZMOD k^3-n] ∧ e^3*A n C D ≡ 729*n^4 [ZMOD k^3-n] := by
  have a : e*C ≡ 9*k*n [ZMOD k^3-n] := Int.modEq_iff_dvd.mpr ⟨-k,by linear_combination -f.c⟩
  have b : e*D ≡ 0 [ZMOD k^3-n] := Int.modEq_iff_dvd.mpr ⟨-4,by linear_combination -f.d⟩
  have z : k^3 ≡ n [ZMOD k^3-n] := Int.modEq_iff_dvd.mpr ⟨-1,by ring⟩
  refine ⟨a,?_⟩
  rw [show e^3*A n C D=(e*C)^3+n*(e*D)^3 by unfold A;ring]
  refine ((a.pow 3).add ((b.pow 3).mul_left n)).trans ?_
  rw [show (9*k*n)^3+n*0^3=k^3*(729*n^3) by ring,
    show 729*n^4=n*(729*n^3) by ring]
  exact z.mul_right _

theorem Row.inner_dvd (w : Row n C D (A n C D*u) Y d T V U) (h : Data n C D U)
    (f : Frame n k C D e) : k^3-n ∣ 3*k*n*e^5+(729*n^4*u)^2 := by
  have dv : k^3-n∣D := f.units.2.2.dvd_of_dvd_mul_left
    (by rw [f.d]; exact dvd_mul_left ..)
  have root := dvd_trans dv (w.root_back h)
  have v := ((f.residues.1.mul_right (e^5)).add
    (((f.residues.2.mul_right u).pow 2).mul_left 3)).dvd_iff
  have mt := v.mp (by
    rw [show e*C*e^5+3*(e^3*A n C D*u)^2=e^6*(C+3*(A n C D*u)^2) by ring]
    exact dvd_mul_of_dvd_right root _)
  rw [show 9*k*n*e^5+3*(729*n^4*u)^2=3*(3*k*n*e^5+(729*n^4*u)^2) by ring] at mt
  exact f.split.three.dvd_of_dvd_mul_left mt

#print axioms Frame.residues
#print axioms Row.inner_dvd

end ThreeCubesResearch.CubicBalance
