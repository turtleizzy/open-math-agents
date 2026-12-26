import EisensteinCube
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Algebra.Order.Ring.Abs

/-! A global splitting test for a primitive depressed cubic with square
discriminant. The exceptional condition at three distinguishes the
ramified cubic from the split case. -/

namespace ThreeCubesResearch.Dec26GU

open EisensteinCube

/-- Extraction of an actual cube in the Eisenstein basis. The two integer
coordinates used for the extraction are (l - 3n)/2 and (l + 3n)/2. -/
theorem norm_cube {l n c : ℤ} (eq : l^2 + 27*n^2 = 4*c^3)
    (cop : IsCoprime c (3*n)) :
    ∃ r t : ℤ, c = r^2-r*t+t^2 ∧ n = r*t*(r-t) ∧
      l = (r+t)*(r-2*t)*(2*r-t) := by
  have even : (2 : ℤ) ∣ l - 3*n := by
    apply Int.prime_two.dvd_of_dvd_pow (n := 2)
    refine ⟨2*c^3 - 9*n^2 - 3*l*n, ?_⟩
    linear_combination eq
  obtain ⟨a, ha⟩ := even
  let b := a + 3*n
  have sub : b-a = 3*n := by dsimp [b]; ring
  have add : a+b = l := by omega
  have norm : a^2-a*b+b^2 = c^3 := by
    have e : 4*(a^2-a*b+b^2-c^3)=0 := by
      linear_combination eq + (a+b+l)*add + 3*(b-a+3*n)*sub
    omega
  have cop3 : IsCoprime 3 (a^2-a*b+b^2) := by
    rw [norm]
    exact cop.of_mul_right_left.symm.pow_right
  have copab : IsCoprime a b := by
    obtain ⟨u,v,uv⟩ := (show IsCoprime (c^3) (3*n) from cop.pow_left)
    refine ⟨u*(a-b)-v,u*b+v,?_⟩
    linear_combination u*norm + v*sub + uv
  have con : a ≡ b [ZMOD 3] := by
    change a%3 = b%3
    omega
  have un : ¬(3 : ℤ) ∣ a := by
    intro div
    exact Int.prime_three.not_isUnit (copab.isUnit_of_dvd' div (by omega))
  obtain ⟨r,t,ra,rb⟩ := parametrized copab cop3 con un norm
  refine ⟨r,t,?_,?_,?_⟩
  · apply (show Odd 3 by decide).pow_injective
    change c^3 = (r^2-r*t+t^2)^3
    rw [←norm,ra,rb]
    unfold realCube imagCube
    ring
  · rw [ra,rb] at sub
    unfold imagCube at sub
    linarith
  · rw [←add,ra,rb]
    exact sum_factors r t

def shape (a b : ℤ) : ℤ := a^2+a*b+b^2

def prod (a b : ℤ) : ℤ := -a*b*(a+b)

def discRoot (a b : ℤ) : ℤ := (a-b)*(2*a+b)*(a+2*b)

/-- Primitive coefficients, a square discriminant and the condition at
three force all three roots to be rational integers. -/
theorem primitive_split {s b d : ℤ} (cp : IsCoprime s b)
    (disc : d^2 = 4*s^3-27*b^2) (ram : 3 ∣ s → 27 ∣ d) :
    ∃ x y : ℤ, s = shape x y ∧ b = prod x y := by
  by_cases hs : (3 : ℤ) ∣ s
  · obtain ⟨w, hw⟩ := ram hs
    obtain ⟨h, hh⟩ := hs
    rw [hw,hh] at disc
    rw [hh] at cp
    have eq : b^2+27*w^2=4*h^3 := by linarith
    have co : IsCoprime h (3*w) := by
      obtain ⟨u,v,uv⟩ := (show IsCoprime h (b^2) from cp.of_mul_left_right.pow_right)
      refine ⟨u+4*v*h^2,-9*v*w,?_⟩
      linear_combination uv - v*eq
    obtain ⟨r,t,hr,_,hb⟩ := norm_cube eq co
    refine ⟨2*r-t,2*t-r,?_,?_⟩
    · rw [hh,hr]; unfold shape; ring
    · rw [hb]; unfold prod; ring
  · have co : IsCoprime s (3*b) :=
      (Int.prime_three.coprime_iff_not_dvd.mpr hs).symm.mul_right cp
    obtain ⟨r,t,hr,ht,_⟩ := norm_cube (show d^2+27*b^2=4*s^3 by omega) co
    refine ⟨r,-t,?_,?_⟩
    · rw [hr]; unfold shape; ring
    · rw [ht]; unfold prod; ring

#print axioms norm_cube
#print axioms primitive_split

end ThreeCubesResearch.Dec26GU
