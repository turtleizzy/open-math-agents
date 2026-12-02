import FermatFace
import Mathlib.RingTheory.PrincipalIdealDomain

/-! A characteristic-three obstruction for the initial polynomials on a Newton
face where the three coordinates would all be dominant. -/
namespace ThreeCubesResearch.TernaryNewtonFace

open Polynomial
local notation "R" => (ZMod 3)[X]

private theorem derivative_factor {a b t : R} (cop : IsCoprime a b) (e : a*b=t^3) :
    derivative a=0 := by
  obtain ⟨f,u,h⟩ := exists_associated_pow_of_mul_eq_pow' cop e
  obtain ⟨c,_,hc⟩ := Polynomial.isUnit_iff.mp u.isUnit
  rw [←hc] at h
  have zero : derivative (f^3)=0 := by
    simp only [derivative_pow,show ((3:ℕ):ZMod 3)=0 by decide,map_zero,zero_mul]
  have eq := congrArg derivative h
  simpa [derivative_mul,zero] using eq.symm

/-- After clearing cubes, the two factors coprime to the distinguished
variable cannot have a third factor accounting for a noncubic exponent. -/
theorem primitive_face {a b c t : R} {e : ℕ} (a0 : a≠0) (b0 : b≠0) (c0 : c≠0)
    (sum : a+b+c=0) (ab : IsCoprime a b) (ac : IsCoprime a c) (bc : IsCoprime b c)
    (aX : IsCoprime a X) (bX : IsCoprime b X) (eq : a*b*c*X^e=t^3) : 3∣e := by
  have da := derivative_factor ((ab.mul_right ac).mul_right aX.pow_right)
    (show a*(b*c*X^e)=t^3 by rw [←eq]; ring)
  have db := derivative_factor ((ab.symm.mul_right bc).mul_right bX.pow_right)
    (show b*(a*c*X^e)=t^3 by rw [←eq]; ring)
  have dc := congrArg derivative sum
  simp [da,db] at dc
  have de := congrArg derivative eq
  simp only [derivative_mul,derivative_pow,derivative_X,da,db,dc,zero_mul,add_zero,
    mul_zero,zero_add,mul_one,show ((3:ℕ):ZMod 3)=0 by decide,map_zero] at de
  have left := mul_ne_zero (mul_ne_zero a0 b0) c0
  have nx := pow_ne_zero (e-1) (show (X:R)≠0 from X_ne_zero)
  have he : C (e:ZMod 3)=(0:R) := (mul_eq_zero.mp ((mul_eq_zero.mp de).resolve_left left)).resolve_right nx
  exact (CharP.cast_eq_zero_iff (ZMod 3) 3 e).mp (C_eq_zero.mp he)

/-- Clearing the common factor and choosing the two coordinates that are units
at zero removes all auxiliary coprimality assumptions. -/
theorem monomial_product {A B C T : R} {e : ℕ} (A0 : A≠0) (B0 : B≠0) (C0 : C≠0)
    (sum : A+B+C=0) (eq : A*B*C*X^e=T^3) : 3∣e := by
  classical
  let g := gcd A B
  have ng : g≠0 := gcd_ne_zero_of_left A0
  obtain ⟨a,ea⟩ := gcd_dvd_left A B
  obtain ⟨b,eb⟩ := gcd_dvd_right A B
  change A=g*a at ea
  change B=g*b at eb
  let c := -(a+b)
  have ec : C=g*c := by dsimp [c]; linear_combination sum-ea-eb
  have a0 : a≠0 := by intro h; apply A0; simp [ea,h]
  have b0 : b≠0 := by intro h; apply B0; simp [eb,h]
  have c0 : c≠0 := by intro h; apply C0; simp [ec,h]
  have abc : a+b+c=0 := by dsimp [c]; ring
  have cop : IsCoprime a b := by
    have ca : a = A / g := EuclideanDomain.eq_div_of_mul_eq_left ng ((mul_comm a g).trans ea.symm)
    have cb : b = B / g := EuclideanDomain.eq_div_of_mul_eq_left ng ((mul_comm b g).trans eb.symm)
    rw [ca,cb]
    exact isCoprime_div_gcd_div_gcd (p := A) B0
  have ac : IsCoprime a c := by
    dsimp [c]
    exact (IsCoprime.neg_right_iff _ _).mpr (by simpa [add_comm] using cop.add_mul_left_right 1)
  have bc : IsCoprime b c := by
    dsimp [c]
    exact (IsCoprime.neg_right_iff _ _).mpr (by simpa [add_comm] using cop.symm.add_mul_left_right 1)
  have raw : T^3=g^3*(a*b*c*X^e) := by rw [←eq,ea,eb,ec]; ring
  obtain ⟨t,et⟩ : g∣T := (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : (3:ℕ)≠0)).mp
    ⟨_,raw⟩
  rw [et,mul_pow] at raw
  have clean := mul_left_cancel₀ (pow_ne_zero 3 ng) raw
  have nzX : ¬ IsUnit (X:R) := (show Prime (X:R) from prime_X).not_isUnit
  have one (u v : R) (h : IsCoprime u v) (hv : X∣u) : IsCoprime v X := by
    apply IsCoprime.symm
    apply (show Prime (X:R) from prime_X).coprime_iff_not_dvd.mpr
    intro e
    exact nzX (h.isUnit_of_dvd' hv e)
  by_cases h : X∣a
  · apply primitive_face b0 c0 a0 (by linear_combination abc) bc cop.symm ac.symm
        (one a b cop h) (one a c ac h)
    calc _ = a*b*c*X^e := by ring
         _ = t^3 := clean.symm
  have aX := ((show Prime (X:R) from prime_X).coprime_iff_not_dvd.mpr h).symm
  by_cases k : X∣b
  · apply primitive_face c0 a0 b0 (by linear_combination abc) ac.symm bc.symm cop
        (one b c bc k) aX
    calc _ = a*b*c*X^e := by ring
         _ = t^3 := clean.symm
  exact primitive_face a0 b0 c0 abc cop ac bc aX
    ((show Prime (X:R) from prime_X).coprime_iff_not_dvd.mpr k).symm clean.symm

#print axioms monomial_product
#print axioms primitive_face
end ThreeCubesResearch.TernaryNewtonFace
