import Dec29ICNPowers

/-! The exact first nonzero digit of the change in the orbit value. -/
namespace ThreeCubesResearch.ICN.Tensor.Wild
open Matrix

theorem first_two (i : ℕ) :
    ∃ a b c : ℤ, vec i = ![3*a-1, 3*b+1, c] := by
  induction i with
  | zero => exact ⟨0,0,-1,by rw [vec, pow_zero, one_mulVec]; rfl⟩
  | succ i ih =>
    obtain ⟨a,b,c,h⟩ := ih
    rw [additive, h, pow_one]
    refine ⟨-5*a-9*b-2*c-1, 3*a+4*b+c, -2*(3*a-1)-3*(3*b+1)-2*c, ?_⟩
    ext j
    simp only [Matrix.mulVec, vec3_dotProduct]
    fin_cases j <;> simp [A] <;> ring

private theorem first_delta (i : ℕ) :
    ∃ w : ℤ, value (i+1) = value i + 3*(2+3*w) := by
  obtain ⟨a,b,c,h⟩ := first_two i
  suffices e : (9:ℤ) ∣ value (i+1) - value i - 6 by
    obtain ⟨w,hw⟩ := e
    exact ⟨w, by omega⟩
  rw [value, value, additive, h, pow_one, f, f]
  simp only [Matrix.mulVec, vec3_dotProduct]
  simp [A]
  ring_nf
  omega

private def deriv (a b c x y z : ℤ) :=
  2*a*b*x + a^2*y - (b^2+2*a*c+2*a*b)*z

private theorem expand (a b c x y z m : ℤ) :
    ∃ w : ℤ, f ![a+9*m*x, b+9*m*y, c+3*m*z] =
      f ![a,b,c] + 9*m*(deriv a b c x y z + 3*w) := by
  refine ⟨-2*a*c*y - 2*b*c*x - 2*b*c*y - c^2*x +
    m^2*(27*x^2*y - 54*x*y*z - 9*x*z^2 - 27*y^2*z) +
    m*(6*a*x*y - 6*a*y*z - a*z^2 + 3*b*x^2 - 6*b*x*z - 6*b*y*z -
      18*c*x*y - 6*c*x*z - 9*c*y^2), ?_⟩
  simp [f, deriv]
  ring

private theorem digit (a b c x y z : ℤ) :
    ∃ w : ℤ, deriv (3*a-1) (3*b+1) c (-3*(3*b+1)-c+3*x)
      ((3*a-1)+4*(3*b+1)+2*c+3*y) (-(3*a-1)-6*(3*b+1)-3*c+9*z) = 1 + 3*w := by
  suffices hd : (3:ℤ) ∣ deriv (3*a-1) (3*b+1) c (-3*(3*b+1)-c+3*x)
      ((3*a-1)+4*(3*b+1)+2*c+3*y) (-(3*a-1)-6*(3*b+1)-3*c+9*z) - 1 by
    obtain ⟨w,hw⟩ := hd
    exact ⟨w, by omega⟩
  simp only [deriv]
  ring_nf
  omega

private theorem next_delta (i k : ℕ) :
    ∃ w : ℤ, value (i+3^(k+1)) = value i + 9*(3:ℤ)^k*(1+3*w) := by
  obtain ⟨a,b,c,h⟩ := first_two i
  obtain ⟨W,hW⟩ := powers k
  let e := W *ᵥ vec i
  let x := -3*(3*b+1)-c+3*e 0
  let y := (3*a-1)+4*(3*b+1)+2*c+3*e 1
  let z := -(3*a-1)-6*(3*b+1)-3*c+9*e 2
  have hv : vec (i+3^(k+1)) =
      ![(3*a-1)+9*(3:ℤ)^k*x, (3*b+1)+9*(3:ℤ)^k*y, c+3*(3:ℤ)^k*z] := by
    rw [additive, hW, add_mulVec, one_mulVec, smul_mulVec, add_mulVec, smul_mulVec]
    change vec i + (3*(3:ℤ)^k) • (B *ᵥ vec i + (9:ℤ) • e) = _
    rw [h]
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, vec3_dotProduct]
    fin_cases j <;> simp [B, x, y, z] <;> ring
  obtain ⟨w,hw⟩ := expand (3*a-1) (3*b+1) c x y z ((3:ℤ)^k)
  obtain ⟨r,hr⟩ := digit a b c (e 0) (e 1) (e 2)
  change deriv (3*a-1) (3*b+1) c x y z = _ at hr
  refine ⟨r+w, ?_⟩
  rw [value, value, hv, h, hw, hr]
  ring

def slope (k : ℕ) : ℤ := if k = 0 then 2 else 1

theorem delta (i k : ℕ) :
    ∃ w : ℤ, value (i+3^k) = value i + (3:ℤ)^(k+1)*(slope k + 3*w) := by
  cases k with
  | zero => exact first_delta i
  | succ k =>
    obtain ⟨w,hw⟩ := next_delta i k
    refine ⟨w, ?_⟩
    rw [hw]
    simp only [slope, Nat.succ_ne_zero, if_false]
    ring

#print axioms first_two
#print axioms delta
end ThreeCubesResearch.ICN.Tensor.Wild
