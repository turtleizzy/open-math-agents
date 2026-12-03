import Mathlib.Data.Rat.Lemmas
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic

/-! An explicit rational representation of every integer with square reduced denominator. -/

namespace ThreeCubesResearch.UniversalExactSquareDenominator

def K (n : ℤ) : ℤ := 648 * n - 1

def X (k : ℤ) : ℤ := k^3 + 12*k^2 + 36*k + 24
def Y (k : ℤ) : ℤ := -12*k^2 - 36*k - 24
def Z (k : ℤ) : ℤ := -k^3 - 12*k^2 - 12*k
def D (k : ℤ) : ℤ := (6*k)^2

theorem seed (s : ℚ) :
    (1+6*s+9*s^2+3*s^3)^3 + (-6*s-9*s^2-3*s^3)^3 + (-1-6*s-3*s^2)^3 =
      9*s^2*(2+s) := by ring

theorem weighted_identity (n : ℤ) :
    X (K n)^3 + Y (K n)^3 + Z (K n)^3 = n * D (K n)^3 := by
  unfold X Y Z D K
  ring

theorem K_ne (n : ℤ) : K n ≠ 0 := by unfold K; omega

theorem X_coprime (n : ℤ) : IsCoprime (X (K n)) (D (K n)) := by
  let k := K n
  have h6 : IsCoprime (X k) 6 := by
    refine ⟨-1, 108*n*(k^2-k+1)+2*k^2+6*k+4, ?_⟩
    dsimp [X, k, K]
    ring
  have hk : IsCoprime (X k) k := by
    refine ⟨27*n, -(27*n*(k^2+12*k+36)+1), ?_⟩
    dsimp [X, k, K]
    ring
  exact (h6.mul_right hk).pow_right

private theorem den_of_coprime {a b : ℤ} (hb : b ≠ 0) (h : IsCoprime a b) :
    ((a:ℚ) / b).den = b.natAbs := by
  rw [← Rat.divInt_eq_div, Rat.den_divInt, if_neg hb,
    Int.isCoprime_iff_gcd_eq_one.mp h.symm, Nat.div_one]

theorem exact_individual (n : ℤ) :
    let k := K n
    (((X k : ℤ) : ℚ) / D k).den = (6*k.natAbs)^2 ∧
    (((Y k : ℤ) : ℚ) / D k).den = k.natAbs^2 ∧
    (((Z k : ℤ) : ℚ) / D k).den = 36*k.natAbs := by
  dsimp only
  let k := K n
  change (((X k : ℤ) : ℚ) / D k).den = (6*k.natAbs)^2 ∧
    (((Y k : ℤ) : ℚ) / D k).den = k.natAbs^2 ∧
    (((Z k : ℤ) : ℚ) / D k).den = 36*k.natAbs
  have hk : k ≠ 0 := K_ne n
  have hq : (k:ℚ) ≠ 0 := by exact_mod_cast hk
  have hd : D k ≠ 0 := pow_ne_zero _ (mul_ne_zero (by norm_num) hk)
  constructor
  · rw [den_of_coprime hd (X_coprime n)]
    simp [D, Int.natAbs_pow, Int.natAbs_mul]
  constructor
  · let b := -216*n*(k+2)
    have hy : Y k = 36*b := by dsimp [Y, b, k, K]; ring
    have hb : IsCoprime b k := by
      refine ⟨-972*n, -(324*n*(k+3)+1), ?_⟩
      dsimp [b, k, K]; ring
    have he : ((Y k:ℤ):ℚ)/D k = (b:ℚ)/(k^2:ℤ) := by
      rw [hy]; unfold D; push_cast; field_simp; ring
    rw [he, den_of_coprime (pow_ne_zero _ hk) hb.pow_right, Int.natAbs_pow]
  · let c := -k^2-12*k-12
    have hz : Z k = k*c := by dsimp [Z,c]; ring
    have h6 : IsCoprime c 6 := by
      refine ⟨-1, -(108*n*(k-1)+2*k+2), ?_⟩
      dsimp [c, k, K]; ring
    have hc : IsCoprime c k := by
      refine ⟨-54*n, -(54*n*(k+12)+1), ?_⟩
      dsimp [c, k, K]; ring
    have h36 : IsCoprime c 36 := by
      convert h6.pow_right (n:=2) using 1
      norm_num
    have he : ((Z k:ℤ):ℚ)/D k = (c:ℚ)/(36*k:ℤ) := by
      rw [hz]; unfold D; push_cast; field_simp; ring
    rw [he, den_of_coprime (mul_ne_zero (by norm_num) hk) (h36.mul_right hc)]
    simp [Int.natAbs_mul]

theorem every_integer (n : ℤ) :
    ∃ x y z : ℚ, x^3+y^3+z^3 = n ∧
      Nat.lcm x.den (Nat.lcm y.den z.den) = (6*(K n).natAbs)^2 := by
  let k := K n
  refine ⟨(X k:ℚ)/D k, (Y k:ℚ)/D k, (Z k:ℚ)/D k, ?_, ?_⟩
  · have h : D k ≠ 0 := pow_ne_zero _ (mul_ne_zero (by norm_num) (K_ne n))
    have hd : (D k:ℚ) ≠ 0 := by exact_mod_cast h
    have hw := weighted_identity n
    change X k ^ 3 + Y k ^ 3 + Z k ^ 3 = n * D k ^ 3 at hw
    field_simp
    rw [mul_comm] at hw
    exact_mod_cast hw
  · obtain ⟨hx, hy, hz⟩ := exact_individual n
    change (((X (K n):ℤ):ℚ)/D (K n)).den.lcm
      ((((Y (K n):ℤ):ℚ)/D (K n)).den.lcm (((Z (K n):ℤ):ℚ)/D (K n)).den) = _
    rw [hx, hy, hz]
    apply Nat.lcm_eq_left
    apply Nat.lcm_dvd
    · exact ⟨36, by ring⟩
    · exact ⟨(K n).natAbs, by ring⟩

#print axioms every_integer
#print axioms exact_individual

end ThreeCubesResearch.UniversalExactSquareDenominator
