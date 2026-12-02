import HBMTranslatedLatticeChart
import HBMTranslatedLatticeBox

/-! Cross-product congruences in a fixed finite-index chart. The reduced
modulus loses only a factor dividing the square of the fixed determinant. -/
namespace ThreeCubesResearch.HBMTranslatedCrossChart
open Finset Matrix HBMTranslatedLatticeBox HBMTranslatedLatticeChart HBMTranslatedPrimitiveTriples
open scoped Matrix

theorem push {m : ℕ} (A : Mat) (x y : Vec) (h : minors m x y) :
    minors m (A *ᵥ x) (A *ᵥ y) := by
  intro i j
  have e : (A *ᵥ x) i*(A *ᵥ y) j-(A *ᵥ x) j*(A *ᵥ y) i =
      ∑ k,∑ l,A i k*A j l*(x k*y l-x l*y k) := by
    simp only [mulVec,dotProduct,Fin.sum_univ_three];ring
  rw [e]
  exact Finset.dvd_sum (fun k _ => Finset.dvd_sum (fun l _ => dvd_mul_of_dvd_right (h k l) _))

theorem pull {m : ℕ} (mp : 0< m) (A : Mat) (x y : Vec) (h : minors m (A *ᵥ x) (A *ᵥ y)) :
    minors (m/m.gcd (A.det.natAbs^2)) x y := by
  have hv := push A.adjugate _ _ h
  simp only [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec] at hv
  intro i j
  have cur := hv i j
  change (m:ℤ)∣A.det*x i*(A.det*y j)-A.det*x j*(A.det*y i) at cur
  rw [show A.det*x i*(A.det*y j)-A.det*x j*(A.det*y i)=A.det^2*(x i*y j-x j*y i) by ring] at cur
  have nat := Int.natAbs_dvd_natAbs.2 cur
  simp only [Int.natAbs_natCast,Int.natAbs_mul,Int.natAbs_pow] at nat
  let a := (x i*y j-x j*y i).natAbs
  have congr : A.det.natAbs^2*a ≡ A.det.natAbs^2*0 [MOD m] := by
    rw [Nat.mul_zero];exact Nat.modEq_zero_iff_dvd.2 nat
  have red := Nat.ModEq.cancel_left_div_gcd mp congr
  rw [←Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
  exact Nat.modEq_zero_iff_dvd.1 red

#print axioms pull
end ThreeCubesResearch.HBMTranslatedCrossChart
