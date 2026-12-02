import HarmonicFailurePatterns
import Mathlib.NumberTheory.Bertrand

/-! A growing auxiliary prime for the matching estimate. Both the modulus
and the length of the short interval are controlled on every late scale. -/
namespace ThreeCubesResearch.SquareRootChordModuli
open Filter

theorem choice {H : ℕ} (hp : 0<H) :
    ∀ᶠ j : ℕ in atTop,∃l : ℕ,l.Prime ∧ 3<l ∧
      2^(j/2)<l*(2*H*(j+1)^2) ∧ H*(j+1)^2*l^2*(j+1)^2≤2^j := by
  obtain ⟨K,large⟩ := eventually_atTop.mp (HarmonicFailurePatterns.room (24*H) 2)
  filter_upwards [eventually_ge_atTop (2*K)] with j hj
  let t := j+1
  let k := j/2
  let A := 2*H*t^2
  let u := 2^k/A
  have ap : 0<A := by dsimp [A,t];positivity
  have tbound : t≤2*(k+1) := by dsimp [t,k];omega
  have large' : 3*A≤2^k := calc
    _ = (6*H)*t^2 := by dsimp [A];ring
    _ ≤ (6*H)*(2*(k+1))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left tbound _)
    _ = 24*H*(k+1)^2 := by ring
    _ ≤ 2^k := large k (by dsimp [k];omega)
  have u3 : 3≤u := (Nat.le_div_iff_mul_le ap).mpr large'
  obtain ⟨l,lp,ll,lu⟩ := Nat.exists_prime_lt_and_le_two_mul u (by omega)
  refine ⟨l,lp,lt_of_le_of_lt u3 ll,(Nat.div_lt_iff_lt_mul ap).mp ll,?_⟩
  have len : H*t^2*l≤2^k := calc
    _ ≤ H*t^2*(2*u) := Nat.mul_le_mul_left _ lu
    _ = u*A := by dsimp [A];ring
    _ ≤ 2^k := Nat.div_mul_le_self ..
  calc H*(j+1)^2*l^2*(j+1)^2 = H*(t^2*l)^2 := by dsimp [t];ring
       _ ≤ H^2*(t^2*l)^2 := Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)
       _ = (H*t^2*l)^2 := by ring
       _ ≤ (2^k)^2 := Nat.pow_le_pow_left len _
       _ ≤ 2^j := by rw [←pow_mul];apply Nat.pow_le_pow_right (by decide);dsimp [k];omega

#print axioms choice
end ThreeCubesResearch.SquareRootChordModuli
