import SharpSplitPrimeCancellation
import SmoothPrimeCancellationPower
import ThreeAdicCubeDensity

/-! Uniform proportions when all coordinates must be divisible by an
entire prime power, in the two cases of the general reduction. -/
namespace ThreeCubesResearch.GeneralCancellationPowers
open CancellationCounts SmoothPrimeCancellation

theorem split {p : ℕ} [Fact p.Prime] (hs : p%3=1) (e k : ℕ) (n : ℤ) :
    count (p^(3*e)*p^(k+1)) ((p:ℤ)^(3*e)*n) ≤
      (2*e+1)*rowCount (0:V (p^e)) ((p^e)^2*p^(k+1)) (((p^e:ℕ):ℤ)^3*n) :=
  power_proportion (by omega) e k n (SharpSplitPrimeCancellation.finite hs n)

theorem three (e k : ℕ) (n : ℤ) (h : ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9])) :
    count (3^((k+2)+3*e)) ((27:ℤ)^e*n) ≤
      (6*e+1)*rowCount (0:V (3^e)) ((3^e)^2*3^(k+2)) (((3^e:ℕ):ℤ)^3*n) := by
  have low := SharpThreeCancellation.lower k n h
  have size : ((3:ℕ)^e)^6=729^e := by rw [pow_right_comm]; rfl
  have mul := Nat.mul_le_mul_left (2*e) low
  rw [ThreeAdicCubeDensity.iterate,power_divisible_row,size]
  calc
    _ ≤ 729^e*(count (3^(k+2)) n + 2*e*(3*count (3^(k+2)) n)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_left mul _)
    _ = _ := by ring

#print axioms split
#print axioms three
end ThreeCubesResearch.GeneralCancellationPowers
