import Dec29FXWildDerivative

/-! Coprime factorization and the first inseparable direction. -/
namespace ThreeCubesResearch.FX.WildTwo
open Polynomial

local notation "F" => ZMod 3
local notation "R" => (ZMod 3)[X]

variable {U D Z A B H W : R}

theorem initial (hu : U ≠ 0) (hd : D ≠ 0)
    (e : U*D^2 + Z^3 = 0) :
    ∃ H A B : R, IsCoprime H A ∧ A ≠ 0 ∧ H ≠ 0 ∧ B ≠ 0 ∧
      U = A^3*B ∧ D = H^3*B ∧ Z = -A*H^2*B := by
  have hz : Z ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : 3 ≠ 0),add_zero] at e
    exact mul_ne_zero hu (pow_ne_zero 2 hd) e
  let g := GCDMonoid.gcd (-D) Z
  let H := -D/g
  let A := Z/g
  have cop : IsCoprime H A := isCoprime_div_gcd_div_gcd hz
  have gn : g ≠ 0 := gcd_ne_zero_of_right hz
  have d : g * H = -D := EuclideanDomain.mul_div_cancel' gn (gcd_dvd_left _ _)
  have c : g * A = Z := EuclideanDomain.mul_div_cancel' gn (gcd_dvd_right _ _)
  have an : A ≠ 0 := right_div_gcd_ne_zero hz
  have hn : H ≠ 0 := left_div_gcd_ne_zero (neg_ne_zero.mpr hd)
  have rel : A^3 * D = H^3 * U := by
    apply mul_left_cancel₀ (pow_ne_zero 3 gn)
    rw [←mul_assoc,←mul_assoc,←mul_pow,←mul_pow,d,c]
    linear_combination D*e
  have dv := (cop.symm.pow_left.pow_right (n:=3)).dvd_of_dvd_mul_left
    (show A^3 ∣ H^3*U from ⟨D,rel.symm⟩)
  obtain ⟨B,hB⟩ := dv
  have b : D = H^3*B := by
    apply mul_left_cancel₀ (pow_ne_zero 3 an)
    rw [rel,hB]
    ring
  have bn : B ≠ 0 := by intro be; exact hd (b.trans (by rw [be,mul_zero]))
  refine ⟨H,A,B,cop,an,hn,bn,hB,b,?_⟩
  apply mul_right_cancel₀ hn
  rw [←c]
  rw [b] at d
  linear_combination A*d

theorem force_first (ha : H.natDegree ≠ 0) (cop : IsCoprime H A)
    (e : H^3 ∣ (W+A^3)^3 - (A*W^2)*H^2) :
    derivative H = 0 := by
  have d : H ∣ (W+A^3)^3 := by
    convert dvd_add ((dvd_pow_self _ (by decide : 3 ≠ 0)).trans e)
      (dvd_mul_of_dvd_right (dvd_pow_self H (by decide : 2 ≠ 0)) (A*W^2)) using 1
    ring
  have cw : IsCoprime H W := by
    apply coprime_shift (n:=3) _ (show IsCoprime H (-(A^3)) from cop.pow_right.neg_right)
    rwa [sub_neg_eq_add]
  exact cubic_forcing ha (cop.mul_right cw.pow_right) e

#print axioms initial
#print axioms force_first
end ThreeCubesResearch.FX.WildTwo
