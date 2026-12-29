import Dec29MapThreeBranch
import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.Algebra.Polynomial.Derivation

/-! Logarithmic Jacobians over the residue field. The outer indeterminate is the first coordinate. -/
namespace ThreeCubesResearch.MapThree

open Polynomial

variable {K : Type*} [Field K] [CharP K 3]
noncomputable section
local notation "R" => Polynomial (K[X])

def dv : Derivation K R R :=
  PolynomialModule.equivPolynomialSelf.compDer derivative'.mapCoeffs

def jac (P Q : R) : R := derivative P * dv Q - dv P * derivative Q

def area (P Q : R) : R := X * jac P Q

omit [CharP K 3] in
theorem area_add (P Q S : R) : area (P+Q) S=area P S+area Q S := by
  simp only [area,jac,map_add]
  ring

omit [CharP K 3] in
theorem area_mul (P Q S : R) : area (P*Q) S=P*area Q S+Q*area P S := by
  simp only [area,jac,derivative_mul,Derivation.leibniz,smul_eq_mul]
  ring

omit [CharP K 3] in
theorem area_skew (P Q : R) : area P Q = -area Q P := by
  unfold area jac
  ring

omit [CharP K 3] in
@[simp] theorem area_same (P : R) : area P P=0 := by
  unfold area jac
  ring

omit [CharP K 3] in
@[simp] theorem area_one (P : R) : area 1 P=0 := by
  simp [area,jac]

omit [CharP K 3] in
theorem area_sq (P Q : R) : area (P^2) Q=2*P*area P Q := by
  rw [pow_two,area_mul]
  ring

theorem area_cube (P Q : R) : area (P^3) Q=0 := by
  have h3 : (3:R)=0 := by simpa using CharP.cast_eq_zero R 3
  rw [show P^3=P^2*P by ring,area_mul,area_sq]
  linear_combination P^2*area P Q*h3

omit [CharP K 3] in
theorem area_X (n : ℕ) (P : R) : X^n ∣ area (X^n) P := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, area_mul]
    apply dvd_add
    · exact mul_dvd_mul_left _ (show X ∣ area X P from dvd_mul_right _ _)
    · rw [mul_comm (X^n)]
      exact mul_dvd_mul_left _ ih

omit [CharP K 3] in
theorem area_order {P Q : R} {m n : ℕ} (hp : X^m ∣ P) (hq : X^n ∣ Q) :
    X^(m+n) ∣ area P Q := by
  obtain ⟨F,rfl⟩ := hp
  obtain ⟨G,rfl⟩ := hq
  rw [pow_add,area_mul,area_skew F,area_skew (X^m),area_mul,area_mul]
  have cross : X^m*X^n ∣ area (X^n) (X^m : R) := by
    have hv (i : ℕ) : dv (X^i:R) = 0 := by
      rw [Derivation.leibniz_pow]
      have hx : dv (X:R)=0 := by
        change PolynomialModule.equivPolynomialSelf (derivative'.mapCoeffs (X:R))=0
        rw [Derivation.mapCoeffs_X,map_zero]
      rw [hx,smul_zero,smul_zero]
    simp [area,jac,hv]
  obtain ⟨p,hp⟩ := area_X n F
  obtain ⟨q,hq⟩ := area_X m G
  obtain ⟨z,hz⟩ := cross
  rw [hp,hz,area_skew G (X^m),hq]
  exact ⟨-area G F-G*p+F*q-F*G*z,by ring⟩

#print axioms area_mul
#print axioms area_cube
#print axioms area_order

end

end ThreeCubesResearch.MapThree
