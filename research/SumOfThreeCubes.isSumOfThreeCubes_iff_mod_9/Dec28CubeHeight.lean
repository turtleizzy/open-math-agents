import Dec28CubeLift
import Dec28CubeSize

/-! A single cube with a divisor of exponent 57/119 in its difference from n. -/
namespace ThreeCubesResearch.CubeFactor

variable {n m v u : ℤ}

/-- A bound independent of the chosen parameter. -/
def bound (n : ℤ) : ℤ := (27*|n|)^19 * scale^7

theorem leading_cube {n m v : ℤ} (e : n*m=3*v) :
    let u := seed n m
    729*leading u v^3=n*grown u*P (grown u)^3 := by
  let u := seed n m
  change 729*leading u v^3=n*grown u*P (grown u)^3
  rw [grown,←mul_assoc,show n*u=729*v^3 from seed_eq e]
  unfold leading grown
  ring

theorem leading_bound (e : n*m=3*v) (hu : 1≤ seed n m) :
    let u := seed n m
    |leading u v|^3 ≤ 27*|n| * (-grown u)^7 := by
  let u := seed n m
  change |leading u v|^3 ≤ 27*|n| * (-grown u)^7
  have h1 : 1≤ -grown u := (grown_bound hu).1
  have hsq : 0 ≤ grown u^2 := sq_nonneg _
  have hb : |P (grown u)| ≤ 27*(-grown u)^2 := by
    rw [abs_le]
    unfold P
    constructor <;> nlinarith
  have h := congrArg abs (leading_cube e)
  simp only [abs_mul,abs_pow,show |(729:ℤ)|=729 by decide] at h
  apply le_of_mul_le_mul_left _ (by decide : (0:ℤ)<729)
  rw [h,abs_of_nonpos (show grown u ≤ 0 by omega)]
  calc
    _ ≤ |n| * (-grown u) * (27 * (-grown u)^2)^3 := by gcongr
    _ = 729 * (27 * |n| * (-grown u)^7) := by ring

theorem height (e : n*m=3*v) (hu : 1≤ seed n m) :
    let u := seed n m
    |leading u v|^57 ≤ bound n * factor u^119 := by
  let u := seed n m
  change |leading u v|^57 ≤ bound n * factor u^119
  have hg : 1 ≤ -grown u := (grown_bound hu).1
  have b := leading_bound e hu
  have hh := (factor_bound hu).2
  calc
    _ = (|leading u v|^3)^19 := by rw [←pow_mul]
    _ ≤ (27*|n| * (-grown u)^7)^19 := by gcongr
    _ = (27*|n|)^19 * (-grown u)^133 := by rw [mul_pow,←pow_mul]
    _ ≤ (27*|n|)^19 * (scale^7 * factor u^119) := by
      exact mul_le_mul_of_nonneg_left hh (by positivity)
    _ = bound n * factor u^119 := by rw [bound,mul_assoc]

#print axioms height

end ThreeCubesResearch.CubeFactor
