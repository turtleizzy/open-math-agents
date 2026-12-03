import Mathlib

/-! Finite arithmetic on the everywhere locally integral total 15 at level 417.
The paper proof identifies the division polynomials in the final finite test. -/
namespace ThreeCubesResearch.FixedTotalRank417

private def positiveDivs : Finset ℤ := (986:ℕ).divisors.image fun d : ℕ => (d:ℤ)
private def signedDivs : Finset ℤ := positiveDivs ∪ (positiveDivs.image fun d => -d)

private theorem signed_mem {a : ℤ} (h : a∣986) : a∈signedDivs := by
  have hm : a.natAbs ∈ (986:ℕ).divisors :=
    Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr h, by decide⟩
  have ha : |a| ∈ positiveDivs :=
    Finset.mem_image.mpr ⟨a.natAbs,hm,Int.natCast_natAbs a⟩
  by_cases hpos : 0≤a
  · exact Finset.mem_union_left _ (by simpa [abs_of_nonneg hpos] using ha)
  · apply Finset.mem_union_right _ (Finset.mem_image.mpr ⟨|a|,ha,?_⟩)
    rw [abs_of_neg (lt_of_not_ge hpos),neg_neg]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem no_factors : ∀ a∈signedDivs,∀ b∈signedDivs,∀ c∈signedDivs,
     a+b+c=30 → a*b*c≠986 := by decide

theorem no_integer_triple (x y z : ℤ) (tot : x+y+z=15) : x^3+y^3+z^3≠417 := by
  intro hit
  have eq : (x+y+z)^3-(x^3+y^3+z^3)=3*((x+y)*(y+z)*(z+x)) := by ring
  rw [tot,hit] at eq
  have h : (x+y)*(y+z)*(z+x)=986 := by omega
  apply no_factors (x+y) (signed_mem (h ▸ dvd_mul_of_dvd_left (dvd_mul_right ..) _))
    (y+z) (signed_mem (h ▸ dvd_mul_of_dvd_left (dvd_mul_left ..) _))
    (z+x) (signed_mem (h ▸ dvd_mul_left ..)) (by linarith) h

theorem marked : (11:ℤ)^3+16^3+18^3=3^3*417 ∧ (11:ℤ)+16+18=3*15 ∧ ¬(3:ℤ)∣11 := by decide

theorem hensel_seed : (1:ℤ)+19-5=15 ∧ 1^3+19^3+(-5:ℤ)^3-417=3^5*26 ∧
    3*((1:ℤ)^2-(-5)^2)=3^2*(-8) := by decide

def denPoly (X : ZMod 47) := 3*X^4+900*X^3+3*29580*X^2+3*972196*X
def twoSquared (X : ZMod 47) := 4*X^3+900*X^2+2*29580*X+972196
def fourDivTwo (X : ZMod 47) := 2*X^6+900*X^5+5*29580*X^4+10*972196*X^3-
    29580*972196*X-972196^2
def numPoly (X : ZMod 47) := X*(denPoly X)^2-twoSquared X*fourDivTwo X

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem no_tripled_abscissa : ∀ X : ZMod 47,
    9*numPoly X≠ -986*(denPoly X)^2 ∧
    numPoly X≠ -102*(denPoly X)^2 ∧ numPoly X≠ -87*(denPoly X)^2 := by decide

end ThreeCubesResearch.FixedTotalRank417

#print axioms ThreeCubesResearch.FixedTotalRank417.no_integer_triple
#print axioms ThreeCubesResearch.FixedTotalRank417.marked
#print axioms ThreeCubesResearch.FixedTotalRank417.hensel_seed
#print axioms ThreeCubesResearch.FixedTotalRank417.no_tripled_abscissa
