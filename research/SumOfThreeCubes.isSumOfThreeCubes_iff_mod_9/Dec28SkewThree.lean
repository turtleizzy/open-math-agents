import Dec28MarkedDraw

/-! The ramified prime excludes the zero projection even when the transfer norm is unrestricted. -/
namespace ThreeCubesResearch.CubicBalance

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer

variable {n k e C D Y d r : ℤ} {U : Vec ℤ} {T V : Eis}

theorem clear_three {a b x : ℤ} (na : a≠0) (eq : a^2*x=3*b^2) :
    ∃ y : ℤ, x=3*y^2 := by
  have h : a^2∣(3*b)^2 := ⟨3*x,by linear_combination -3*eq⟩
  obtain ⟨z,hz⟩ := (Int.pow_dvd_pow_iff (by decide : 2≠0)).mp h
  have sq : z^2=3*x := by
    apply mul_left_cancel₀ (pow_ne_zero 2 na)
    rw [←mul_pow,←hz]
    linear_combination -3*eq
  obtain ⟨y,dy⟩ := Int.prime_three.dvd_of_dvd_pow (show (3:ℤ)∣z^2 from ⟨x,sq⟩)
  rw [dy] at sq
  exact ⟨y,by linarith only [sq]⟩

theorem Row.recover (w : Row n C D r Y d T V U) (a : A n C D≠0) :
    ∃ y : ℤ, D*Y-C=3*y^2 := by
  apply clear_three (b:=r*B n C D r) a
  linear_combination -w.base

theorem Frame.base_three (f : Frame n k C D e) (w : Row n C D r Y d T V U) :
    Y ≡ k [ZMOD 3] := by
  obtain ⟨y,hy⟩ := w.recover f.bounds.2.2.ne'
  have u : e*D*Y ≡ e*D*k [ZMOD 3] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨k^4-4*n*k-e*y^2,?_⟩
    linear_combination k*f.d - f.c - e*hy
  have cp : IsCoprime (3:ℤ) (e*D) := by
    rw [f.d]
    exact (show IsCoprime (3:ℤ) 4 from ⟨-1,1,by decide⟩).mul_right f.split.three.symm
  exact cancel_mod cp u

theorem Frame.unit_three (f : Frame n k C D e) (w : Row n C D r Y d T V U) :
    ¬3∣Y^3-n := by
  intro h
  have p := (((f.base_three w).pow 3).sub_right n).dvd_iff.mp h
  have := f.split 3 Nat.prime_three p
  contradiction

theorem Frame.off_axis (f : Frame n k C D e) (w : Row n C D r Y d T V U) :
    ¬3∣ell T := by
  intro h
  have dn : 3∣T.norm := by
    rw [norm_formula,show T.re^2-T.re*T.im+T.im^2=ell T^2-3*T.re*T.im by unfold ell;ring]
    exact dvd_sub (dvd_pow h (by decide)) (dvd_mul_of_dvd_left (dvd_mul_right ..) _)
  apply f.unit_three w
  rw [w.eq,map_mul]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left dn _) _

#print axioms Row.recover
#print axioms Frame.base_three
#print axioms Frame.off_axis

end ThreeCubesResearch.CubicBalance
