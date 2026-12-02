import FormalConjectures.Wikipedia.SumOfThreeCubes
import Mathlib.Tactic

/-!
# Universal Denominator Cancellation via Elliptic Multiplication on Fixed Pair-Sum Fibers

On a fixed-total fiber `x + y + z = S`, a primitive rational point `P = (X/D, Y/D, Z/D)` with
`D ∣ X + Y + Z` lies in the formal group `E₁(ℚ_p) + T` at every prime `p ∣ D`, so no positive
multiple `k • P` can ever cancel `D`; only elliptic *division* (`k • Q = P + t`) can descend.

On the fixed pair-sum Mordell fiber `C_{n, d} : x³ + y³ + z³ = n, x + y = d`, the geometry is
reversed: when `D ∣ Z` and `D ∤ X, Y`, `d = D² d₀` causes the Weierstrass model
`Y² = X³ + 432 d³(4n - d³)` to become non-minimal at `p ∣ D`. On the rescaled good-reduction
model `Ŷ² = X̂³ + 432 d₀³(4n - D⁶ d₀³)`, the point `P` reduces to a smooth finite non-2-torsion
point, whereas the `p`-integral locus is the 2-torsion point `Ŷ ≡ 0 (mod p)`. Hence *elliptic
multiplication* `P ↦ 2P, 3P` explicitly cancels `D`.

Main theorems proved here (zero `sorry`, standard axioms only):
1. `mordell_model_of_pairSum`, `pairSum_double_identity`, `pairSum_triple_identity`: exact
   Mordell group-law formulas for `2P` and `3P` on `C_{n, d}`.
2. `universal_cancellation_via_tripling`: for **every** integer `D ≥ 2` (even or odd, prime or
   composite, split, inert, or divisible by 3) and **every** threshold `B : ℤ`, there exists
   `n > B` with `n ≡ 1 [ZMOD D]`, `IsCoprime n D`, `n ≡ 1 [ZMOD 9]`, a primitive rational triple
   `(X₀/D, Y₀/D, Z₀/D)` with `IsCoprime X₀ D` and `IsCoprime Y₀ D` (so `D` is the exact reduced
   denominator) and `X₀³ + Y₀³ + Z₀³ = D³ n`, whose exact elliptic triple `3P` on `C_{n, d}` is
   integral (`x₃³ + y₃³ + z₃³ = n`).
3. `all_seven_mod9_classes_tripling`: for **every** integer `D ≥ 2` with `¬ (3 ∣ D)` and **every**
   admissible residue `r ∈ {0, 1, 2, 3, 6, 7, 8}`, there exists a coprime target `n ≡ r [ZMOD 9]`
   with `IsCoprime n D` admitting genuine primitive denominator-`D` cancellation via `3P`.
4. `pairSum_doubling_cancellation` & `pairSum_doubling_three_obstruction`: fixed-pair-sum
   doubling `2P` cancels every odd divisor `D ∣ 1 + 6 u + 6 u²` (including all primes
   `p ≡ ±1 (mod 12)`), hits `{0, 1, 2, 7, 8} (mod 9)` (bypassing the `{2, 7} (mod 9)` obstruction
   of fixed-total halving), and obeys a sharp 3-adic obstruction ruling out `n ≡ 3, 6 (mod 9)`.
-/

namespace ThreeCubesResearch.PairSumMultiplicationCancellation

/-- Integer representation as a sum of three cubes. -/
def Represents (n : ℤ) : Prop := ∃ x y z : ℤ, n = x ^ 3 + y ^ 3 + z ^ 3

/-- Exact isomorphism between `C_{n, d} : x³ + y³ + z³ = n, x + y = d` and the Mordell curve
`Y² = X³ + 432 d³(4n - d³)`. -/
theorem mordell_model_of_pairSum (x y z n d : ℚ) (hd : x + y = d) (hn : x ^ 3 + y ^ 3 + z ^ 3 = n) :
    (36 * d ^ 2 * (x - y)) ^ 2 = (-12 * d * z) ^ 3 + 432 * d ^ 3 * (4 * n - d ^ 3) := by
  subst hd hn
  ring

/-- Exact elliptic doubling `2P` on the fixed pair-sum curve `C_{n, d}`, verified both as a
cube-sum identity and as matching the tangent duplication formula on `Y² = X³ + B`. -/
theorem pairSum_double_identity (x y z : ℚ) (hd : x + y ≠ 0) (hw : x - y ≠ 0) :
    let d := x + y
    let w := x - y
    let n := x ^ 3 + y ^ 3 + z ^ 3
    let z₂ := -2 * z - 3 * z ^ 4 / (d * w ^ 2)
    let w₂ := -w - 6 * z ^ 3 * (d * w ^ 2 + z ^ 3) / (d ^ 2 * w ^ 3)
    let x₂ := (d + w₂) / 2
    let y₂ := (d - w₂) / 2
    let X := -12 * d * z
    let Y := 36 * d ^ 2 * w
    let lam := 3 * X ^ 2 / (2 * Y)
    let X₂ := lam ^ 2 - 2 * X
    let Y₂ := lam * (X - X₂) - Y
    x₂ + y₂ = d ∧
    x₂ ^ 3 + y₂ ^ 3 + z₂ ^ 3 = n ∧
    -12 * d * z₂ = X₂ ∧
    36 * d ^ 2 * w₂ = Y₂ := by
  dsimp only
  refine ⟨by ring, ?_, ?_, ?_⟩ <;> field_simp [hd, hw] <;> ring

/-- Exact elliptic tripling `3P` on the fixed pair-sum curve `C_{n, d}`, verified both as a
cube-sum identity and as matching `2P + P` in the chord group law on `Y² = X³ + B`. -/
theorem pairSum_triple_identity (x y z : ℚ)
    (hd : x + y ≠ 0) (hw : x - y ≠ 0) (hz : z ≠ 0)
    (hden : (x + y) * (x - y) ^ 2 + z ^ 3 ≠ 0) :
    let d := x + y
    let w := x - y
    let n := x ^ 3 + y ^ 3 + z ^ 3
    let A := d * w ^ 2
    let z₃ := (-A ^ 3 - 3 * A ^ 2 * z ^ 3 + 3 * z ^ 9) / (3 * z ^ 2 * (A + z ^ 3) ^ 2)
    let w₃ := w * (2 * A + 3 * z ^ 3) *
      (A ^ 3 + 3 * A ^ 2 * z ^ 3 + 9 * A * z ^ 6 + 9 * z ^ 9) / (9 * z ^ 3 * (A + z ^ 3) ^ 3)
    let x₃ := (d + w₃) / 2
    let y₃ := (d - w₃) / 2
    let X := -12 * d * z
    let Y := 36 * d ^ 2 * w
    let lam₂ := 3 * X ^ 2 / (2 * Y)
    let X₂ := lam₂ ^ 2 - 2 * X
    let Y₂ := lam₂ * (X - X₂) - Y
    let lam₃ := (Y₂ - Y) / (X₂ - X)
    let X₃ := lam₃ ^ 2 - X - X₂
    let Y₃ := lam₃ * (X - X₃) - Y
    x₃ + y₃ = d ∧
    x₃ ^ 3 + y₃ ^ 3 + z₃ ^ 3 = n ∧
    -12 * d * z₃ = X₃ ∧
    36 * d ^ 2 * w₃ = Y₃ := by
  intro d w n A z₃ w₃ x₃ y₃ X Y lam₂ X₂ Y₂ lam₃ X₃ Y₃
  have hd' : d ≠ 0 := hd
  have hw' : w ≠ 0 := hw
  have hden' : A + z ^ 3 ≠ 0 := hden
  have hA0 : A ≠ 0 := mul_ne_zero hd' (pow_ne_zero 2 hw')
  have hX2 : X₂ = 12 * d * z * (2 * A + 3 * z ^ 3) / A := by
    dsimp only [X₂, lam₂, X, Y, A]
    field_simp [hd', hw']
    ring
  have hY2 : Y₂ = -36 * d ^ 2 * w * (A ^ 2 + 6 * A * z ^ 3 + 6 * z ^ 6) / A ^ 2 := by
    dsimp only [Y₂, lam₂, X, Y]
    rw [hX2]
    dsimp only [A]
    field_simp [hd', hw']
    ring
  have hXdiff : X₂ - X = 36 * d * z * (A + z ^ 3) / A := by
    rw [hX2]
    dsimp only [X]
    field_simp [hA0]
    ring
  have hYdiff : Y₂ - Y = -72 * d ^ 2 * w * (A ^ 2 + 3 * A * z ^ 3 + 3 * z ^ 6) / A ^ 2 := by
    rw [hY2]
    dsimp only [Y]
    field_simp [hA0]
    ring
  have hlam3 : lam₃ = -2 * d * w * (A ^ 2 + 3 * A * z ^ 3 + 3 * z ^ 6) / (A * z * (A + z ^ 3)) := by
    dsimp only [lam₃]
    rw [hYdiff, hXdiff]
    field_simp [hd', hw', hz, hden', hA0]
    ring
  have hX3 : X₃ = 4 * d * (A ^ 3 + 3 * A ^ 2 * z ^ 3 - 3 * z ^ 9) / (z ^ 2 * (A + z ^ 3) ^ 2) := by
    dsimp only [X₃]
    rw [hlam3, hX2]
    have hdw2 : d * w ^ 2 = A := rfl
    dsimp only [X]
    field_simp [hd', hw', hz, hden', hA0]
    linear_combination 4 * d * (A ^ 2 + 3 * A * z ^ 3 + 3 * z ^ 6) ^ 2 * hdw2
  refine ⟨by dsimp only [x₃, y₃]; ring, ?_, ?_, ?_⟩
  · have hcube : x₃ ^ 3 + y₃ ^ 3 = d * (d ^ 2 + 3 * w₃ ^ 2) / 4 := by dsimp only [x₃, y₃]; ring
    have hn' : n = d * (d ^ 2 + 3 * w ^ 2) / 4 + z ^ 3 := by dsimp only [n, d, w]; ring
    rw [hcube, hn']
    have hkey : 3 * d * w₃ ^ 2 + 4 * z₃ ^ 3 = 3 * A + 4 * z ^ 3 := by
      have hdw2 : d * w ^ 2 = A := rfl
      dsimp only [z₃, w₃]
      field_simp [hz, hden']
      linear_combination
        3 * (2 * A + 3 * z ^ 3) ^ 2 *
          (A ^ 3 + 3 * A ^ 2 * z ^ 3 + 9 * A * z ^ 6 + 9 * z ^ 9) ^ 2 * hdw2
    have hdw2 : d * w ^ 2 = A := rfl
    linear_combination hkey / 4 - hdw2 * (3 / 4)
  · dsimp only [z₃]
    rw [hX3]
    field_simp [hz, hden']
    ring
  · dsimp only [Y₃, w₃]
    rw [hlam3, hX3]
    dsimp only [X, Y]
    field_simp [hd', hw', hz, hden', hA0]
    ring

/- ### Branch 1: Universal tripling cancellation for every integer `D ≥ 2` -/

/-- Exact Branch-1 algebraic identity: for `u = k W₀²`, `q = 1 - 3 u`, `d₀ = 3 k`, `W = q W₀`,
and `D * t = u - 1`, both the primitive denominator-`D` rational triple and its elliptic triple
`3P` satisfy the exact cube-sum identities for the same target `n`. -/
theorem tripling_branch1_identities (D k W₀ t : ℤ) (ht : D * t = k * W₀ ^ 2 - 1) :
    let u := k * W₀ ^ 2
    let q := 1 - 3 * u
    let d₀ := 3 * k
    let W := q * W₀
    let X₂ := D ^ 3 * d₀ + W
    let Y₂ := D ^ 3 * d₀ - W
    let Z₁ := D * q
    let w₃ := 3 * W₀ * t * (6 * u ^ 3 - 12 * u ^ 2 + 6 * u - 1)
    let x₂ := D ^ 2 * d₀ + w₃
    let y₂ := D ^ 2 * d₀ - w₃
    let z₃ := -9 * u ^ 3 + 18 * u ^ 2 - 9 * u + 1
    let N₄ := (3 * D ^ 2 * k) ^ 3 + (1 - 3 * u) ^ 2 * (4 - 3 * u)
    X₂ ^ 3 + Y₂ ^ 3 + (2 * Z₁) ^ 3 = 2 * D ^ 3 * N₄ ∧
    x₂ ^ 3 + y₂ ^ 3 + (2 * z₃) ^ 3 = 2 * N₄ := by
  dsimp only
  constructor
  · ring
  · have h1 : D * (3 * W₀ * t * (6 * (k * W₀ ^ 2) ^ 3 - 12 * (k * W₀ ^ 2) ^ 2 +
        6 * (k * W₀ ^ 2) - 1)) =
      3 * W₀ * (k * W₀ ^ 2 - 1) * (6 * (k * W₀ ^ 2) ^ 3 - 12 * (k * W₀ ^ 2) ^ 2 +
        6 * (k * W₀ ^ 2) - 1) := by
      linear_combination (3 * W₀ * (6 * (k * W₀ ^ 2) ^ 3 - 12 * (k * W₀ ^ 2) ^ 2 +
        6 * (k * W₀ ^ 2) - 1)) * ht
    have hsq :
        (D ^ 2 * (3 * k) + 3 * W₀ * t * (6 * (k * W₀ ^ 2) ^ 3 - 12 * (k * W₀ ^ 2) ^ 2 +
          6 * (k * W₀ ^ 2) - 1)) ^ 3 +
        (D ^ 2 * (3 * k) - 3 * W₀ * t * (6 * (k * W₀ ^ 2) ^ 3 - 12 * (k * W₀ ^ 2) ^ 2 +
          6 * (k * W₀ ^ 2) - 1)) ^ 3 =
        2 * (D ^ 2 * (3 * k)) ^ 3 +
        6 * (3 * k) * (D * (3 * W₀ * t * (6 * (k * W₀ ^ 2) ^ 3 - 12 * (k * W₀ ^ 2) ^ 2 +
          6 * (k * W₀ ^ 2) - 1))) ^ 2 := by ring
    rw [hsq, h1]
    ring

/-- The Branch-1 integral point `(x₃, y₃, z₃)` is literally the elliptic triple `3P` of the
primitive denominator-`D` point `P = (X₀/D, Y₀/D, Z₀/D)` on `C_{n, D² d₀}`. -/
theorem tripling_branch1_is_3P (D k W₀ t : ℤ) (hD : (D : ℚ) ≠ 0) (hk : (k : ℚ) ≠ 0)
    (hW₀ : (W₀ : ℚ) ≠ 0) (hq : (1 - 3 * k * W₀ ^ 2 : ℚ) ≠ 0) (ht : D * t = k * W₀ ^ 2 - 1) :
    let u : ℚ := k * W₀ ^ 2
    let q : ℚ := 1 - 3 * u
    let d : ℚ := D ^ 2 * (3 * k)
    let x : ℚ := (D ^ 3 * (3 * k) + q * W₀) / (2 * D)
    let y : ℚ := (D ^ 3 * (3 * k) - q * W₀) / (2 * D)
    let z : ℚ := q
    let w₃ : ℚ := 3 * W₀ * t * (6 * u ^ 3 - 12 * u ^ 2 + 6 * u - 1)
    let x₃ : ℚ := (d + w₃) / 2
    let y₃ : ℚ := (d - w₃) / 2
    let z₃ : ℚ := -9 * u ^ 3 + 18 * u ^ 2 - 9 * u + 1
    let A : ℚ := (x + y) * (x - y) ^ 2
    x + y = d ∧
    (-A ^ 3 - 3 * A ^ 2 * z ^ 3 + 3 * z ^ 9) / (3 * z ^ 2 * (A + z ^ 3) ^ 2) = z₃ ∧
    (x - y) * (2 * A + 3 * z ^ 3) *
      (A ^ 3 + 3 * A ^ 2 * z ^ 3 + 9 * A * z ^ 6 + 9 * z ^ 9) /
      (9 * z ^ 3 * (A + z ^ 3) ^ 3) = w₃ ∧
    x₃ + y₃ = d := by
  intro u q d x y z w₃ x₃ y₃ z₃ A
  have htQ : (D : ℚ) * t = u - 1 := by dsimp only [u]; exact_mod_cast ht
  have hq0 : q ≠ 0 := by dsimp only [q, u]; simpa [mul_assoc] using hq
  have hxy : x + y = d := by dsimp only [x, y, d]; field_simp [hD]; ring
  have hxmy : x - y = q * W₀ / D := by dsimp only [x, y]; field_simp [hD]; ring
  have hAeq : A = 3 * u * q ^ 2 := by
    dsimp only [A]
    rw [hxy, hxmy]
    dsimp only [d, u]
    field_simp [hD]
  have hAz3 : A + z ^ 3 = q ^ 2 := by
    rw [hAeq]
    dsimp only [z, q]
    ring
  refine ⟨hxy, ?_, ?_, by dsimp only [x₃, y₃]; ring⟩
  · rw [hAz3, hAeq]
    dsimp only [z, z₃]
    have hq_def : q = 1 - 3 * u := rfl
    field_simp [hq0]
    rw [hq_def]
    ring
  · rw [hxmy, hAz3, hAeq]
    dsimp only [z, w₃]
    have ht' : (t : ℚ) = (u - 1) / D := by
      rw [eq_div_iff hD]
      linarith
    rw [ht']
    have hq_def : q = 1 - 3 * u := rfl
    field_simp [hD, hq0]
    rw [hq_def]
    ring

private theorem isCoprime_of_mod_eq_one {a D : ℤ} (h : D ∣ a - 1) : IsCoprime a D := by
  obtain ⟨q, hq⟩ := h
  refine ⟨1, -q, ?_⟩
  linarith

private theorem isCoprime_of_mod_eq_neg_one {a D : ℤ} (h : D ∣ a + 1) : IsCoprime a D := by
  obtain ⟨q, hq⟩ := h
  refine ⟨-1, q, ?_⟩
  linarith

private theorem isCoprime_of_mod_eq_two_odd {a D : ℤ} (hodd : Odd D) (h : D ∣ a - 2) :
    IsCoprime a D := by
  obtain ⟨q, hq⟩ := h
  obtain ⟨r, hr⟩ := hodd
  refine ⟨-r, r * q + 1, ?_⟩
  linear_combination -r * hq + hr

private theorem isCoprime_of_mod_eq_neg_two_odd {a D : ℤ} (hodd : Odd D) (h : D ∣ a + 2) :
    IsCoprime a D := by
  obtain ⟨q, hq⟩ := h
  obtain ⟨r, hr⟩ := hodd
  refine ⟨r, 1 - r * q, ?_⟩
  linear_combination r * hq + hr

/-- **Universal Good-Reduction Denominator Cancellation Theorem**:
For **every** integer `D ≥ 2` (even or odd, prime or composite, split, inert, or divisible by 3)
and **every** lower bound `B : ℤ`, there exists a target `n > B` with `n ≡ 1 [ZMOD D]`,
`IsCoprime n D`, and `n ≡ 1 [ZMOD 9]`, together with:
- a primitive denominator-`D` triple `(X₀, Y₀, Z₀)` satisfying `X₀³ + Y₀³ + Z₀³ = D³ n`,
  `IsCoprime X₀ D`, `IsCoprime Y₀ D`, and `D ∣ Z₀`;
- an integral triple `(x₃, y₃, z₃)` satisfying `x₃³ + y₃³ + z₃³ = n` on the same fixed pair-sum
  curve `X₀ + Y₀ = D (x₃ + y₃)`, equal to the exact elliptic triple `3P` of `(X₀/D, Y₀/D, Z₀/D)`. -/
theorem universal_cancellation_via_tripling (D : ℤ) (hD : 2 ≤ D) (B : ℤ) :
    ∃ (n X₀ Y₀ Z₀ x₃ y₃ z₃ d : ℤ),
      B < n ∧
      n ≡ 1 [ZMOD D] ∧
      IsCoprime n D ∧
      n ≡ 1 [ZMOD 9] ∧
      X₀ ^ 3 + Y₀ ^ 3 + Z₀ ^ 3 = D ^ 3 * n ∧
      IsCoprime X₀ D ∧
      IsCoprime Y₀ D ∧
      D ∣ Z₀ ∧
      X₀ + Y₀ = D * d ∧
      x₃ + y₃ = d ∧
      x₃ ^ 3 + y₃ ^ 3 + z₃ ^ 3 = n := by
  rcases Int.even_or_odd D with ⟨D₀, hD₀⟩ | hodd
  · -- Case 1: D = 2 * D₀ is even (D₀ ≥ 1). Take W₀ = 1, k = 1 + 2 * D * m.
    have hD₀_pos : 1 ≤ D₀ := by omega
    have hD_eq : D = 2 * D₀ := by omega
    let m : ℤ := max 1 (|B| + 2)
    have hm : 1 ≤ m := le_max_left _ _
    have hmB : |B| + 2 ≤ m := le_max_right _ _
    let k : ℤ := 1 + 2 * D * m
    let q : ℤ := 1 - 3 * k
    let d : ℤ := 12 * D₀ ^ 2 * k
    let X₀ : ℤ := 12 * D₀ ^ 3 * k - (1 + 3 * D * m)
    let Y₀ : ℤ := 12 * D₀ ^ 3 * k + (1 + 3 * D * m)
    let Z₀ : ℤ := D * q
    let w₃ : ℤ := 6 * m * (6 * k ^ 3 - 12 * k ^ 2 + 6 * k - 1)
    let x₃ : ℤ := 6 * D₀ ^ 2 * k + 3 * m * (6 * k ^ 3 - 12 * k ^ 2 + 6 * k - 1)
    let y₃ : ℤ := 6 * D₀ ^ 2 * k - 3 * m * (6 * k ^ 3 - 12 * k ^ 2 + 6 * k - 1)
    let z₃ : ℤ := -9 * k ^ 3 + 18 * k ^ 2 - 9 * k + 1
    let n : ℤ := 432 * D₀ ^ 6 * k ^ 3 + (1 + 3 * D * m) ^ 2 * (1 - 6 * D * m)
    refine ⟨n, X₀, Y₀, Z₀, x₃, y₃, z₃, d, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- B < n
      have hDm : 2 ≤ D * m := by nlinarith
      have hDm2 : 4 ≤ (D * m) ^ 2 := by nlinarith
      have hDm3 : 8 ≤ (D * m) ^ 3 := by nlinarith
      have hD6 : 64 ≤ D ^ 6 := by
        have h2 : 4 ≤ D ^ 2 := by nlinarith
        have h4 : 16 ≤ D ^ 4 := by nlinarith
        nlinarith
      have hn_eq :
          4 * n = 27 * D ^ 6 * (1 + 2 * D * m) ^ 3 +
            4 * (1 - 27 * (D * m) ^ 2 - 54 * (D * m) ^ 3) := by
        dsimp only [n, k]
        rw [hD_eq]
        ring
      have hgrow : 4 * m ≤ 4 * n := by
        have h1 : 8 * (D * m) ^ 3 ≤ (1 + 2 * D * m) ^ 3 := by
          have : 0 ≤ 1 + 6 * (D * m) + 12 * (D * m) ^ 2 := by positivity
          linarith [show (1 + 2 * D * m) ^ 3 = 1 + 6 * (D * m) + 12 * (D * m) ^ 2 + 8 * (D * m) ^ 3 by ring]
        have h2 : 27 * 64 * (8 * (D * m) ^ 3) ≤ 27 * D ^ 6 * (1 + 2 * D * m) ^ 3 := by
          have hpos : 0 ≤ (1 + 2 * D * m) ^ 3 := by positivity
          nlinarith
        have h3 : (D * m) ^ 2 ≤ (D * m) ^ 3 := by nlinarith
        have h4 : m ≤ (D * m) ^ 3 := by nlinarith
        linarith
      linarith [le_abs_self B]
    · -- n ≡ 1 [ZMOD D]
      refine Int.modEq_iff_dvd.mpr ⟨-(216 * D₀ ^ 5 * k ^ 3 - 27 * D * m ^ 2 - 54 * D ^ 2 * m ^ 3), ?_⟩
      dsimp only [n]
      rw [hD_eq]
      ring
    · -- IsCoprime n D
      apply isCoprime_of_mod_eq_one
      refine ⟨216 * D₀ ^ 5 * k ^ 3 - 27 * D * m ^ 2 - 54 * D ^ 2 * m ^ 3, ?_⟩
      dsimp only [n]
      rw [hD_eq]
      ring
    · -- n ≡ 1 [ZMOD 9]
      refine Int.modEq_iff_dvd.mpr ⟨-(48 * D₀ ^ 6 * k ^ 3 - 3 * (D * m) ^ 2 - 6 * (D * m) ^ 3), ?_⟩
      dsimp only [n]
      ring
    · -- X₀³ + Y₀³ + Z₀³ = D³ n
      dsimp only [X₀, Y₀, Z₀, n, q, k]
      rw [hD_eq]
      ring
    · -- IsCoprime X₀ D
      apply isCoprime_of_mod_eq_neg_one
      refine ⟨6 * D₀ ^ 2 * k - 3 * m, ?_⟩
      dsimp only [X₀]
      rw [hD_eq]
      ring
    · -- IsCoprime Y₀ D
      apply isCoprime_of_mod_eq_one
      refine ⟨6 * D₀ ^ 2 * k + 3 * m, ?_⟩
      dsimp only [Y₀]
      rw [hD_eq]
      ring
    · exact dvd_mul_right D q
    · dsimp only [X₀, Y₀, d]; rw [hD_eq]; ring
    · dsimp only [x₃, y₃, d]; ring
    · -- x₃³ + y₃³ + z₃³ = n
      have hbi := tripling_branch1_identities D k 1 (2 * m) (by dsimp only [k]; ring)
      have h2 := hbi.2
      have hx : D ^ 2 * (3 * k) + 3 * 1 * (2 * m) * (6 * (k * 1 ^ 2) ^ 3 -
          12 * (k * 1 ^ 2) ^ 2 + 6 * (k * 1 ^ 2) - 1) = 2 * x₃ := by
        dsimp only [x₃]; rw [hD_eq]; ring
      have hy : D ^ 2 * (3 * k) - 3 * 1 * (2 * m) * (6 * (k * 1 ^ 2) ^ 3 -
          12 * (k * 1 ^ 2) ^ 2 + 6 * (k * 1 ^ 2) - 1) = 2 * y₃ := by
        dsimp only [y₃]; rw [hD_eq]; ring
      have hz : -9 * (k * 1 ^ 2) ^ 3 + 18 * (k * 1 ^ 2) ^ 2 - 9 * (k * 1 ^ 2) + 1 = z₃ := by
        dsimp only [z₃]; ring
      have hN : (3 * D ^ 2 * k) ^ 3 + (1 - 3 * (k * 1 ^ 2)) ^ 2 * (4 - 3 * (k * 1 ^ 2)) = 4 * n := by
        dsimp only [n, k]; rw [hD_eq]; ring
      rw [hx, hy, hz, hN] at h2
      linarith
  · -- Case 2: D ≥ 3 is odd. Take W₀ = 2, k = 2 * k₁ with 8 * k₁ = 1 + D * t.
    have hD3 : 3 ≤ D := by
      rcases hodd with ⟨r, hr⟩
      omega
    have hcop8 : IsCoprime (8 : ℤ) D := by
      rcases hodd with ⟨r, hr⟩
      have hcop2 : IsCoprime (2 : ℤ) D := ⟨-r, 1, by linarith⟩
      simpa [show (8 : ℤ) = 2 ^ 3 by norm_num] using hcop2.pow_left (m := 3)
    obtain ⟨a₀, b₀, hab⟩ := hcop8
    -- a₀ * 8 + b₀ * D = 1 => 8 * a₀ - 1 = D * (-b₀).
    -- Shift k₁ = a₀ + D * m so that k₁ is large positive.
    let m : ℤ := max 1 (|a₀| + |B| + 2)
    have hm1 : 1 ≤ m := le_max_left _ _
    have hmB : |a₀| + |B| + 2 ≤ m := le_max_right _ _
    let k₁ : ℤ := a₀ + D * m
    have hk₁_pos : 2 ≤ k₁ := by
      have hm_a : |a₀| + 2 ≤ m := by linarith [abs_nonneg B]
      have : |a₀| + 2 ≤ D * m := by nlinarith
      linarith [neg_abs_le a₀]
    have hk₁B : |B| + 2 ≤ k₁ := by
      have : |a₀| + |B| + 2 ≤ D * m := by nlinarith
      linarith [neg_abs_le a₀]
    let t : ℤ := -b₀ + 8 * m
    have ht : D * t = 8 * k₁ - 1 := by
      dsimp only [t, k₁]
      linear_combination -hab
    let k : ℤ := 2 * k₁
    let u : ℤ := 8 * k₁
    let q : ℤ := 1 - 3 * u
    let d : ℤ := 6 * D ^ 2 * k₁
    let X₀ : ℤ := 3 * D ^ 3 * k₁ + q
    let Y₀ : ℤ := 3 * D ^ 3 * k₁ - q
    let Z₀ : ℤ := D * q
    let x₃ : ℤ := 3 * D ^ 2 * k₁ + 3 * t * (6 * u ^ 3 - 12 * u ^ 2 + 6 * u - 1)
    let y₃ : ℤ := 3 * D ^ 2 * k₁ - 3 * t * (6 * u ^ 3 - 12 * u ^ 2 + 6 * u - 1)
    let z₃ : ℤ := -9 * u ^ 3 + 18 * u ^ 2 - 9 * u + 1
    let n : ℤ := 54 * D ^ 6 * k₁ ^ 3 + (1 - 24 * k₁) ^ 2 * (1 - 6 * k₁)
    refine ⟨n, X₀, Y₀, Z₀, x₃, y₃, z₃, d, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- B < n
      have hD6 : 729 ≤ D ^ 6 := by
        have h2 : 9 ≤ D ^ 2 := by nlinarith
        have h4 : 81 ≤ D ^ 4 := by nlinarith
        nlinarith
      have hpoly : n = (54 * D ^ 6 - 3456) * k₁ ^ 3 + 864 * k₁ ^ 2 - 54 * k₁ + 1 := by
        dsimp only [n]; ring
      have h1 : 35910 * k₁ ^ 3 ≤ (54 * D ^ 6 - 3456) * k₁ ^ 3 := by
        have : 0 ≤ k₁ ^ 3 := by positivity
        nlinarith
      have h2 : k₁ ≤ k₁ ^ 3 := by nlinarith
      have h3 : 54 * k₁ ≤ 864 * k₁ ^ 2 := by nlinarith
      linarith [le_abs_self B]
    · -- n ≡ 1 [ZMOD D]
      have h4 : 4 * (n - 1) = D * (216 * D ^ 5 * k₁ ^ 3 - 27 * D * t ^ 2 - 27 * D ^ 2 * t ^ 3) := by
        have hu_eq : 8 * k₁ = 1 + D * t := by linarith
        have h4n : 4 * n = 216 * D ^ 6 * k₁ ^ 3 + (1 - 3 * (8 * k₁)) ^ 2 * (4 - 3 * (8 * k₁)) := by
          dsimp only [n]; ring
        rw [hu_eq] at h4n
        linarith [show (1 - 3 * (1 + D * t)) ^ 2 * (4 - 3 * (1 + D * t)) =
          4 - 27 * D ^ 2 * t ^ 2 - 27 * D ^ 3 * t ^ 3 by ring]
      have hdvd4 : D ∣ 4 * (n - 1) := ⟨216 * D ^ 5 * k₁ ^ 3 - 27 * D * t ^ 2 - 27 * D ^ 2 * t ^ 3, h4⟩
      have hcop4 : IsCoprime D 4 := by
        rcases hodd with ⟨r, hr⟩
        have h2 : IsCoprime D 2 := ⟨1, -r, by linarith⟩
        simpa [show (4 : ℤ) = 2 ^ 2 by norm_num] using h2.pow_right (n := 2)
      exact Int.modEq_iff_dvd.mpr (dvd_neg.mp (by
        have := hcop4.dvd_of_dvd_mul_left hdvd4
        simpa [neg_sub] using this))
    · -- IsCoprime n D
      have h4 : 4 * (n - 1) = D * (216 * D ^ 5 * k₁ ^ 3 - 27 * D * t ^ 2 - 27 * D ^ 2 * t ^ 3) := by
        have hu_eq : 8 * k₁ = 1 + D * t := by linarith
        have h4n : 4 * n = 216 * D ^ 6 * k₁ ^ 3 + (1 - 3 * (8 * k₁)) ^ 2 * (4 - 3 * (8 * k₁)) := by
          dsimp only [n]; ring
        rw [hu_eq] at h4n
        linarith [show (1 - 3 * (1 + D * t)) ^ 2 * (4 - 3 * (1 + D * t)) =
          4 - 27 * D ^ 2 * t ^ 2 - 27 * D ^ 3 * t ^ 3 by ring]
      have hdvd4 : D ∣ 4 * (n - 1) := ⟨_, h4⟩
      have hcop4 : IsCoprime D 4 := by
        rcases hodd with ⟨r, hr⟩
        have h2 : IsCoprime D 2 := ⟨1, -r, by linarith⟩
        simpa [show (4 : ℤ) = 2 ^ 2 by norm_num] using h2.pow_right (n := 2)
      exact isCoprime_of_mod_eq_one (hcop4.dvd_of_dvd_mul_left hdvd4)
    · -- n ≡ 1 [ZMOD 9]
      refine Int.modEq_iff_dvd.mpr ⟨-(6 * D ^ 6 * k₁ ^ 3 - 384 * k₁ ^ 3 + 96 * k₁ ^ 2 - 6 * k₁), ?_⟩
      dsimp only [n]; ring
    · -- X₀³ + Y₀³ + Z₀³ = D³ n
      dsimp only [X₀, Y₀, Z₀, n, q, u]; ring
    · -- IsCoprime X₀ D (X₀ ≡ -2 mod D)
      apply isCoprime_of_mod_eq_neg_two_odd hodd
      refine ⟨3 * D ^ 2 * k₁ - 3 * t, ?_⟩
      dsimp only [X₀, q, u]
      linarith
    · -- IsCoprime Y₀ D (Y₀ ≡ 2 mod D)
      apply isCoprime_of_mod_eq_two_odd hodd
      refine ⟨3 * D ^ 2 * k₁ + 3 * t, ?_⟩
      dsimp only [Y₀, q, u]
      linarith
    · exact dvd_mul_right D q
    · dsimp only [X₀, Y₀, d]; ring
    · dsimp only [x₃, y₃, d]; ring
    · -- x₃³ + y₃³ + z₃³ = n
      have hbi := tripling_branch1_identities D k 2 t (by dsimp only [k]; linarith)
      have h2 := hbi.2
      have hx : D ^ 2 * (3 * k) + 3 * 2 * t * (6 * (k * 2 ^ 2) ^ 3 -
          12 * (k * 2 ^ 2) ^ 2 + 6 * (k * 2 ^ 2) - 1) = 2 * x₃ := by
        dsimp only [x₃, k, u]; ring
      have hy : D ^ 2 * (3 * k) - 3 * 2 * t * (6 * (k * 2 ^ 2) ^ 3 -
          12 * (k * 2 ^ 2) ^ 2 + 6 * (k * 2 ^ 2) - 1) = 2 * y₃ := by
        dsimp only [y₃, k, u]; ring
      have hz : -9 * (k * 2 ^ 2) ^ 3 + 18 * (k * 2 ^ 2) ^ 2 - 9 * (k * 2 ^ 2) + 1 = z₃ := by
        dsimp only [z₃, k, u]; ring
      have hN : (3 * D ^ 2 * k) ^ 3 + (1 - 3 * (k * 2 ^ 2)) ^ 2 * (4 - 3 * (k * 2 ^ 2)) = 4 * n := by
        dsimp only [n, k]; ring
      rw [hx, hy, hz, hN] at h2
      linarith

/- ### Branches 2 and 3: Full coverage of all 7 admissible residue classes mod 9 -/

/-- Exact Branch-2 algebraic identity (`d₀ = k`, `W = 3 q W₀`, `z = q`, `q = 1 - 9 k W₀²`):
reaches `n ≡ 3, 6 (mod 9)` via `3P` for every `D ≥ 2` with `3 ∤ D`. -/
theorem tripling_branch2_identities (D k W₀ t : ℤ) (ht : D * t = 3 * k * W₀ ^ 2 - 1) :
    let v := 3 * k * W₀ ^ 2
    let q := 1 - 3 * v
    let W := 3 * q * W₀
    let X₂ := D ^ 3 * k + W
    let Y₂ := D ^ 3 * k - W
    let Z₁ := D * q
    let w₃ := 9 * W₀ * t * (6 * v ^ 3 - 12 * v ^ 2 + 6 * v - 1)
    let x₂ := D ^ 2 * k + w₃
    let y₂ := D ^ 2 * k - w₃
    let z₃ := -9 * v ^ 3 + 18 * v ^ 2 - 9 * v + 1
    let N₄ := (D ^ 2 * k) ^ 3 + (1 - 3 * v) ^ 2 * (4 - 3 * v)
    X₂ ^ 3 + Y₂ ^ 3 + (2 * Z₁) ^ 3 = 2 * D ^ 3 * N₄ ∧
    x₂ ^ 3 + y₂ ^ 3 + (2 * z₃) ^ 3 = 2 * N₄ := by
  dsimp only
  constructor
  · ring
  · have h1 : D * (9 * W₀ * t * (6 * (3 * k * W₀ ^ 2) ^ 3 - 12 * (3 * k * W₀ ^ 2) ^ 2 +
        6 * (3 * k * W₀ ^ 2) - 1)) =
      9 * W₀ * (3 * k * W₀ ^ 2 - 1) * (6 * (3 * k * W₀ ^ 2) ^ 3 - 12 * (3 * k * W₀ ^ 2) ^ 2 +
        6 * (3 * k * W₀ ^ 2) - 1) := by
      linear_combination (9 * W₀ * (6 * (3 * k * W₀ ^ 2) ^ 3 - 12 * (3 * k * W₀ ^ 2) ^ 2 +
        6 * (3 * k * W₀ ^ 2) - 1)) * ht
    have hsq :
        (D ^ 2 * k + 9 * W₀ * t * (6 * (3 * k * W₀ ^ 2) ^ 3 - 12 * (3 * k * W₀ ^ 2) ^ 2 +
          6 * (3 * k * W₀ ^ 2) - 1)) ^ 3 +
        (D ^ 2 * k - 9 * W₀ * t * (6 * (3 * k * W₀ ^ 2) ^ 3 - 12 * (3 * k * W₀ ^ 2) ^ 2 +
          6 * (3 * k * W₀ ^ 2) - 1)) ^ 3 =
        2 * (D ^ 2 * k) ^ 3 +
        6 * k * (D * (9 * W₀ * t * (6 * (3 * k * W₀ ^ 2) ^ 3 - 12 * (3 * k * W₀ ^ 2) ^ 2 +
          6 * (3 * k * W₀ ^ 2) - 1))) ^ 2 := by ring
    rw [hsq, h1]
    ring

/-- Exact Branch-3 algebraic identity (`d₀ = k`, `W = 9 q W₀`, `z = 3 q`, `q = 1 - 3 k W₀²`):
reaches `n ≡ 0, 2, 7 (mod 9)` via `3P` for every `D ≥ 2` with `3 ∤ D`. -/
theorem tripling_branch3_identities (D k W₀ t : ℤ) (ht : D * t = k * W₀ ^ 2 - 1) :
    let u := k * W₀ ^ 2
    let q := 1 - 3 * u
    let W := 9 * q * W₀
    let X₂ := D ^ 3 * k + W
    let Y₂ := D ^ 3 * k - W
    let Z₁ := 3 * D * q
    let w₃ := 27 * W₀ * t * (6 * u ^ 3 - 12 * u ^ 2 + 6 * u - 1)
    let x₂ := D ^ 2 * k + w₃
    let y₂ := D ^ 2 * k - w₃
    let z₃ := 3 * (-9 * u ^ 3 + 18 * u ^ 2 - 9 * u + 1)
    let N₄ := (D ^ 2 * k) ^ 3 + 27 * (1 - 3 * u) ^ 2 * (4 - 3 * u)
    X₂ ^ 3 + Y₂ ^ 3 + (2 * Z₁) ^ 3 = 2 * D ^ 3 * N₄ ∧
    x₂ ^ 3 + y₂ ^ 3 + (2 * z₃) ^ 3 = 2 * N₄ := by
  dsimp only
  constructor
  · ring
  · have h1 : D * (27 * W₀ * t * (6 * (k * W₀ ^ 2) ^ 3 - 12 * (k * W₀ ^ 2) ^ 2 +
        6 * (k * W₀ ^ 2) - 1)) =
      27 * W₀ * (k * W₀ ^ 2 - 1) * (6 * (k * W₀ ^ 2) ^ 3 - 12 * (k * W₀ ^ 2) ^ 2 +
        6 * (k * W₀ ^ 2) - 1) := by
      linear_combination (27 * W₀ * (6 * (k * W₀ ^ 2) ^ 3 - 12 * (k * W₀ ^ 2) ^ 2 +
        6 * (k * W₀ ^ 2) - 1)) * ht
    have hsq :
        (D ^ 2 * k + 27 * W₀ * t * (6 * (k * W₀ ^ 2) ^ 3 - 12 * (k * W₀ ^ 2) ^ 2 +
          6 * (k * W₀ ^ 2) - 1)) ^ 3 +
        (D ^ 2 * k - 27 * W₀ * t * (6 * (k * W₀ ^ 2) ^ 3 - 12 * (k * W₀ ^ 2) ^ 2 +
          6 * (k * W₀ ^ 2) - 1)) ^ 3 =
        2 * (D ^ 2 * k) ^ 3 +
        6 * k * (D * (27 * W₀ * t * (6 * (k * W₀ ^ 2) ^ 3 - 12 * (k * W₀ ^ 2) ^ 2 +
          6 * (k * W₀ ^ 2) - 1))) ^ 2 := by ring
    rw [hsq, h1]
    ring

private theorem neg_cancellation_witness {D n X₀ Y₀ Z₀ x₃ y₃ z₃ d : ℤ}
    (h1 : X₀ ^ 3 + Y₀ ^ 3 + Z₀ ^ 3 = D ^ 3 * n)
    (h2 : IsCoprime X₀ D) (h3 : IsCoprime Y₀ D) (h4 : IsCoprime n D)
    (h5 : D ∣ Z₀) (h6 : X₀ + Y₀ = D * d) (h7 : x₃ + y₃ = d)
    (h8 : x₃ ^ 3 + y₃ ^ 3 + z₃ ^ 3 = n) :
    (-X₀) ^ 3 + (-Y₀) ^ 3 + (-Z₀) ^ 3 = D ^ 3 * (-n) ∧
    IsCoprime (-X₀) D ∧ IsCoprime (-Y₀) D ∧ IsCoprime (-n) D ∧
    D ∣ (-Z₀) ∧ (-X₀) + (-Y₀) = D * (-d) ∧ (-x₃) + (-y₃) = (-d) ∧
    (-x₃) ^ 3 + (-y₃) ^ 3 + (-z₃) ^ 3 = -n := by
  refine ⟨by linear_combination -h1, h2.neg_left, h3.neg_left, h4.neg_left,
    dvd_neg.mpr h5, by linarith, by linarith, by linear_combination -h8⟩

private theorem isCoprime_three_of_not_dvd {D : ℤ} (h3 : ¬ (3 : ℤ) ∣ D) : IsCoprime (3 : ℤ) D := by
  have hp : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  exact hp.coprime_iff_not_dvd.mpr h3

private theorem pow_six_mod_nine {D : ℤ} (h3 : ¬ (3 : ℤ) ∣ D) : D ^ 6 ≡ 1 [ZMOD 9] := by
  rw [show (9 : ℤ) = (9 : ℕ) from rfl, ← ZMod.intCast_eq_intCast_iff]
  have hnz : (D : ZMod 9).val % 3 ≠ 0 := by
    intro h0
    apply h3
    have hD3 : (D : ZMod 3) = 0 := by
      have : ((D : ZMod 9).val : ZMod 3) = 0 := by
        rw [ZMod.natCast_eq_zero_iff]; omega
      have hcast : ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3) (D : ZMod 9) = (D : ZMod 3) := by
        simp
      rw [← hcast]
      have hval : ((D : ZMod 9).val : ZMod 9) = (D : ZMod 9) := ZMod.natCast_zmod_val _
      rw [← hval, map_natCast]
      exact this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd D 3).mp hD3
  have hcheck : ∀ x : ZMod 9, x.val % 3 ≠ 0 → x ^ 6 = 1 := by decide
  simpa using hcheck (D : ZMod 9) hnz

private theorem cube_mod_nine_of_mod_three {k c : ℤ} (h : k ≡ c [ZMOD 3]) : k ^ 3 ≡ c ^ 3 [ZMOD 9] := by
  obtain ⟨r, hr⟩ := Int.modEq_iff_dvd.mp h
  refine Int.modEq_iff_dvd.mpr ⟨3 * r ^ 3 + 3 * r ^ 2 * k + r * k ^ 2, ?_⟩
  have hc : c = k + 3 * r := by linarith
  rw [hc]
  ring

private theorem cancel_eight_cubes {x y z n : ℤ}
    (h : (2 * x) ^ 3 + (2 * y) ^ 3 + (2 * z) ^ 3 = 2 * (4 * n)) :
    x ^ 3 + y ^ 3 + z ^ 3 = n := by
  have h8 : 8 * (x ^ 3 + y ^ 3 + z ^ 3) = 8 * n := by linear_combination h
  omega

/-- Helper: Branch-3 witness for any `D ≥ 2` with `3 ∤ D` and any prescribed `c ∈ {0, 1, 2}` for
`k mod 3`, hitting `n ≡ 0, 7, 2 (mod 9)` respectively. -/
private theorem branch3_class_witness (D : ℤ) (_hD : 2 ≤ D) (h3 : ¬ (3 : ℤ) ∣ D) (c : ℤ) :
    ∃ (n X₀ Y₀ Z₀ x₃ y₃ z₃ d : ℤ),
      n ≡ 7 * c ^ 3 [ZMOD 9] ∧
      IsCoprime n D ∧
      X₀ ^ 3 + Y₀ ^ 3 + Z₀ ^ 3 = D ^ 3 * n ∧
      IsCoprime X₀ D ∧ IsCoprime Y₀ D ∧ D ∣ Z₀ ∧
      X₀ + Y₀ = D * d ∧ x₃ + y₃ = d ∧
      x₃ ^ 3 + y₃ ^ 3 + z₃ ^ 3 = n := by
  have hcop3D : IsCoprime (3 : ℤ) D := isCoprime_three_of_not_dvd h3
  have hD6_mod9 : D ^ 6 ≡ 1 [ZMOD 9] := pow_six_mod_nine h3
  rcases Int.even_or_odd D with ⟨D₀, hD₀⟩ | hodd
  · -- D even, 3 ∤ D: take W₀ = 1, k ≡ 1 mod (2D) and k ≡ c mod 3.
    have hD_eq : D = 2 * D₀ := by omega
    have h32 : IsCoprime (3 : ℤ) 2 := ⟨1, -1, by norm_num⟩
    have hcop3_2D : IsCoprime (3 : ℤ) (2 * D) := h32.mul_right hcop3D
    obtain ⟨a, b, hab⟩ := id hcop3_2D
    -- a * 3 + b * (2 * D) = 1 => c - (1 + 2 * D * b * (c - 1)) = 3 * (a * (c - 1)).
    let m : ℤ := b * (c - 1)
    let k : ℤ := 1 + 2 * D * m
    have hk_mod3 : k ≡ c [ZMOD 3] := by
      refine Int.modEq_iff_dvd.mpr ⟨a * (c - 1), ?_⟩
      dsimp only [k, m]
      linear_combination -(c - 1) * hab
    let q : ℤ := 1 - 3 * k
    let d : ℤ := 4 * D₀ ^ 2 * k
    let X₀ : ℤ := 4 * D₀ ^ 3 * k - 9 * (1 + 3 * D * m)
    let Y₀ : ℤ := 4 * D₀ ^ 3 * k + 9 * (1 + 3 * D * m)
    let Z₀ : ℤ := 3 * D * q
    let x₃ : ℤ := 2 * D₀ ^ 2 * k + 27 * m * (6 * k ^ 3 - 12 * k ^ 2 + 6 * k - 1)
    let y₃ : ℤ := 2 * D₀ ^ 2 * k - 27 * m * (6 * k ^ 3 - 12 * k ^ 2 + 6 * k - 1)
    let z₃ : ℤ := 3 * (-9 * k ^ 3 + 18 * k ^ 2 - 9 * k + 1)
    let n : ℤ := 16 * D₀ ^ 6 * k ^ 3 + 27 * (1 + 3 * D * m) ^ 2 * (1 - 6 * D * m)
    refine ⟨n, X₀, Y₀, Z₀, x₃, y₃, z₃, d, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- n ≡ 7 * c^3 [ZMOD 9]
      have hk3 : k ^ 3 ≡ c ^ 3 [ZMOD 9] := cube_mod_nine_of_mod_three hk_mod3
      have h4n : 4 * n ≡ D ^ 6 * k ^ 3 [ZMOD 9] := by
        refine Int.modEq_iff_dvd.mpr ⟨-12 * (1 + 3 * D * m) ^ 2 * (1 - 6 * D * m), ?_⟩
        dsimp only [n]; rw [hD_eq]; ring
      have h4n' : 4 * n ≡ c ^ 3 [ZMOD 9] :=
        h4n.trans (by simpa using hD6_mod9.mul hk3)
      have h7 : 7 * (4 * n) ≡ 7 * c ^ 3 [ZMOD 9] := h4n'.mul_left 7
      have h28 : 7 * (4 * n) ≡ n [ZMOD 9] := Int.modEq_iff_dvd.mpr ⟨-3 * n, by ring⟩
      exact h28.symm.trans h7
    · -- IsCoprime n D (n ≡ 27 [ZMOD D], and 3 ∤ D)
      have h27 : D ∣ n - 27 := by
        refine ⟨8 * D₀ ^ 5 * k ^ 3 + 27 * (-27 * D * m ^ 2 - 54 * D ^ 2 * m ^ 3), ?_⟩
        dsimp only [n]; rw [hD_eq]; ring
      have hcop27 : IsCoprime (27 : ℤ) D := by
        simpa [show (27 : ℤ) = 3 ^ 3 by norm_num] using hcop3D.pow_left (m := 3)
      obtain ⟨u, v, huv⟩ := hcop27
      obtain ⟨r, hr⟩ := h27
      exact ⟨u, v - u * r, by linear_combination huv + u * hr⟩
    · dsimp only [X₀, Y₀, Z₀, n, q, k]; rw [hD_eq]; ring
    · -- IsCoprime X₀ D (X₀ ≡ -9 mod D)
      have h9 : D ∣ X₀ + 9 := ⟨2 * D₀ ^ 2 * k - 27 * m, by dsimp only [X₀]; rw [hD_eq]; ring⟩
      have hcop9 : IsCoprime (-9 : ℤ) D := by
        simpa [show (9 : ℤ) = 3 ^ 2 by norm_num] using (hcop3D.pow_left (m := 2)).neg_left
      obtain ⟨u, v, huv⟩ := hcop9
      obtain ⟨r, hr⟩ := h9
      exact ⟨u, v - u * r, by linear_combination huv + u * hr⟩
    · -- IsCoprime Y₀ D (Y₀ ≡ 9 mod D)
      have h9 : D ∣ Y₀ - 9 := ⟨2 * D₀ ^ 2 * k + 27 * m, by dsimp only [Y₀]; rw [hD_eq]; ring⟩
      have hcop9 : IsCoprime (9 : ℤ) D := by
        simpa [show (9 : ℤ) = 3 ^ 2 by norm_num] using hcop3D.pow_left (m := 2)
      obtain ⟨u, v, huv⟩ := hcop9
      obtain ⟨r, hr⟩ := h9
      exact ⟨u, v - u * r, by linear_combination huv + u * hr⟩
    · exact ⟨3 * q, by dsimp only [Z₀]; ring⟩
    · dsimp only [X₀, Y₀, d]; rw [hD_eq]; ring
    · dsimp only [x₃, y₃, d]; ring
    · have hbi := tripling_branch3_identities D k 1 (2 * m) (by dsimp only [k]; ring)
      have h2 := hbi.2
      have hx : D ^ 2 * k + 27 * 1 * (2 * m) * (6 * (k * 1 ^ 2) ^ 3 -
          12 * (k * 1 ^ 2) ^ 2 + 6 * (k * 1 ^ 2) - 1) = 2 * x₃ := by
        dsimp only [x₃]; rw [hD_eq]; ring
      have hy : D ^ 2 * k - 27 * 1 * (2 * m) * (6 * (k * 1 ^ 2) ^ 3 -
          12 * (k * 1 ^ 2) ^ 2 + 6 * (k * 1 ^ 2) - 1) = 2 * y₃ := by
        dsimp only [y₃]; rw [hD_eq]; ring
      have hz : 3 * (-9 * (k * 1 ^ 2) ^ 3 + 18 * (k * 1 ^ 2) ^ 2 - 9 * (k * 1 ^ 2) + 1) = z₃ := by
        dsimp only [z₃]; ring
      have hN : (D ^ 2 * k) ^ 3 + 27 * (1 - 3 * (k * 1 ^ 2)) ^ 2 * (4 - 3 * (k * 1 ^ 2)) = 4 * n := by
        dsimp only [n, k]; rw [hD_eq]; ring
      rw [hx, hy, hz, hN] at h2
      exact cancel_eight_cubes h2
  · -- D odd, 3 ∤ D: take W₀ = 2, k = 2 * k₁ with 8 * k₁ ≡ 1 mod D and 2 * k₁ ≡ c mod 3.
    have hcop2D : IsCoprime (2 : ℤ) D := by
      rcases hodd with ⟨r, hr⟩
      exact ⟨-r, 1, by linarith⟩
    have hcop8D : IsCoprime (8 : ℤ) D := by
      simpa [show (8 : ℤ) = 2 ^ 3 by norm_num] using hcop2D.pow_left (m := 3)
    obtain ⟨a₀, b₀, hab⟩ := id hcop8D
    obtain ⟨a₃, b₃, h3D⟩ := id hcop3D
    -- a₃ * 3 + b₃ * D = 1. Set k₁ = a₀ + D * (b₃ * (2 * c - a₀)) so 8 * k₁ ≡ 1 mod D and 2*k₁ ≡ c mod 3.
    let m : ℤ := b₃ * (2 * c - a₀)
    let k₁ : ℤ := a₀ + D * m
    let k : ℤ := 2 * k₁
    have hk_mod3 : k ≡ c [ZMOD 3] := by
      refine Int.modEq_iff_dvd.mpr ⟨2 * a₃ * (2 * c - a₀) - c, ?_⟩
      dsimp only [k, k₁, m]
      linear_combination -2 * (2 * c - a₀) * h3D
    let t : ℤ := -b₀ + 8 * m
    have ht : D * t = 8 * k₁ - 1 := by dsimp only [t, k₁]; linear_combination -hab
    let u : ℤ := 8 * k₁
    let q : ℤ := 1 - 3 * u
    let d : ℤ := 2 * D ^ 2 * k₁
    let X₀ : ℤ := D ^ 3 * k₁ + 9 * q
    let Y₀ : ℤ := D ^ 3 * k₁ - 9 * q
    let Z₀ : ℤ := 3 * D * q
    let x₃ : ℤ := D ^ 2 * k₁ + 27 * t * (6 * u ^ 3 - 12 * u ^ 2 + 6 * u - 1)
    let y₃ : ℤ := D ^ 2 * k₁ - 27 * t * (6 * u ^ 3 - 12 * u ^ 2 + 6 * u - 1)
    let z₃ : ℤ := 3 * (-9 * u ^ 3 + 18 * u ^ 2 - 9 * u + 1)
    let n : ℤ := 2 * D ^ 6 * k₁ ^ 3 + 27 * (1 - 24 * k₁) ^ 2 * (1 - 6 * k₁)
    refine ⟨n, X₀, Y₀, Z₀, x₃, y₃, z₃, d, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- n ≡ 7 * c^3 [ZMOD 9]
      have hk3 : k ^ 3 ≡ c ^ 3 [ZMOD 9] := cube_mod_nine_of_mod_three hk_mod3
      have h4n : 4 * n ≡ D ^ 6 * k ^ 3 [ZMOD 9] := by
        refine Int.modEq_iff_dvd.mpr ⟨-12 * (1 - 24 * k₁) ^ 2 * (1 - 6 * k₁), ?_⟩
        dsimp only [n, k]; ring
      have h4n' : 4 * n ≡ c ^ 3 [ZMOD 9] :=
        h4n.trans (by simpa using hD6_mod9.mul hk3)
      have h7 : 7 * (4 * n) ≡ 7 * c ^ 3 [ZMOD 9] := h4n'.mul_left 7
      have h28 : 7 * (4 * n) ≡ n [ZMOD 9] := Int.modEq_iff_dvd.mpr ⟨-3 * n, by ring⟩
      exact h28.symm.trans h7
    · -- IsCoprime n D (4 * (n - 27) divisible by D)
      have h4 : 4 * (n - 27) = D * (8 * D ^ 5 * k₁ ^ 3 + 27 * (-27 * D * t ^ 2 - 27 * D ^ 2 * t ^ 3)) := by
        have hu_eq : 8 * k₁ = 1 + D * t := by linarith
        have h4n : 4 * n = 8 * D ^ 6 * k₁ ^ 3 + 27 * (1 - 3 * (8 * k₁)) ^ 2 * (4 - 3 * (8 * k₁)) := by
          dsimp only [n]; ring
        rw [hu_eq] at h4n
        linarith [show (1 - 3 * (1 + D * t)) ^ 2 * (4 - 3 * (1 + D * t)) =
          4 - 27 * D ^ 2 * t ^ 2 - 27 * D ^ 3 * t ^ 3 by ring]
      have hcop4 : IsCoprime D 4 := by
        simpa [show (4 : ℤ) = 2 ^ 2 by norm_num] using hcop2D.symm.pow_right (n := 2)
      have h27 : D ∣ n - 27 := hcop4.dvd_of_dvd_mul_left ⟨_, h4⟩
      have hcop27 : IsCoprime (27 : ℤ) D := by
        simpa [show (27 : ℤ) = 3 ^ 3 by norm_num] using hcop3D.pow_left (m := 3)
      obtain ⟨u', v', huv⟩ := hcop27
      obtain ⟨r, hr⟩ := h27
      exact ⟨u', v' - u' * r, by linear_combination huv + u' * hr⟩
    · dsimp only [X₀, Y₀, Z₀, n, q, u]; ring
    · -- IsCoprime X₀ D (X₀ ≡ -18 mod D)
      have h18 : D ∣ X₀ + 18 := ⟨D ^ 2 * k₁ - 27 * t, by dsimp only [X₀, q, u]; linarith⟩
      have hcop18 : IsCoprime (-18 : ℤ) D := by
        have h9 : IsCoprime (9 : ℤ) D := by
          simpa [show (9 : ℤ) = 3 ^ 2 by norm_num] using hcop3D.pow_left (m := 2)
        simpa [show (-18 : ℤ) = -(2 * 9) by norm_num] using (hcop2D.mul_left h9).neg_left
      obtain ⟨u', v', huv⟩ := hcop18
      obtain ⟨r, hr⟩ := h18
      exact ⟨u', v' - u' * r, by linear_combination huv + u' * hr⟩
    · -- IsCoprime Y₀ D (Y₀ ≡ 18 mod D)
      have h18 : D ∣ Y₀ - 18 := ⟨D ^ 2 * k₁ + 27 * t, by dsimp only [Y₀, q, u]; linarith⟩
      have hcop18 : IsCoprime (18 : ℤ) D := by
        have h9 : IsCoprime (9 : ℤ) D := by
          simpa [show (9 : ℤ) = 3 ^ 2 by norm_num] using hcop3D.pow_left (m := 2)
        simpa [show (18 : ℤ) = 2 * 9 by norm_num] using hcop2D.mul_left h9
      obtain ⟨u', v', huv⟩ := hcop18
      obtain ⟨r, hr⟩ := h18
      exact ⟨u', v' - u' * r, by linear_combination huv + u' * hr⟩
    · exact ⟨3 * q, by dsimp only [Z₀]; ring⟩
    · dsimp only [X₀, Y₀, d]; ring
    · dsimp only [x₃, y₃, d]; ring
    · have hbi := tripling_branch3_identities D k 2 t (by dsimp only [k]; linarith)
      have h2 := hbi.2
      have hx : D ^ 2 * k + 27 * 2 * t * (6 * (k * 2 ^ 2) ^ 3 -
          12 * (k * 2 ^ 2) ^ 2 + 6 * (k * 2 ^ 2) - 1) = 2 * x₃ := by
        dsimp only [x₃, k, u]; ring
      have hy : D ^ 2 * k - 27 * 2 * t * (6 * (k * 2 ^ 2) ^ 3 -
          12 * (k * 2 ^ 2) ^ 2 + 6 * (k * 2 ^ 2) - 1) = 2 * y₃ := by
        dsimp only [y₃, k, u]; ring
      have hz : 3 * (-9 * (k * 2 ^ 2) ^ 3 + 18 * (k * 2 ^ 2) ^ 2 - 9 * (k * 2 ^ 2) + 1) = z₃ := by
        dsimp only [z₃, k, u]; ring
      have hN : (D ^ 2 * k) ^ 3 + 27 * (1 - 3 * (k * 2 ^ 2)) ^ 2 * (4 - 3 * (k * 2 ^ 2)) = 4 * n := by
        dsimp only [n, k]; ring
      rw [hx, hy, hz, hN] at h2
      exact cancel_eight_cubes h2

/-- Helper: Branch-2 witness for any `D ≥ 2` with `3 ∤ D`, hitting `n ≡ 3 [ZMOD 9]`. -/
private theorem branch2_three_mod9_witness (D : ℤ) (_hD : 2 ≤ D) (h3 : ¬ (3 : ℤ) ∣ D) :
    ∃ (n X₀ Y₀ Z₀ x₃ y₃ z₃ d : ℤ),
      n ≡ 3 [ZMOD 9] ∧
      IsCoprime n D ∧
      X₀ ^ 3 + Y₀ ^ 3 + Z₀ ^ 3 = D ^ 3 * n ∧
      IsCoprime X₀ D ∧ IsCoprime Y₀ D ∧ D ∣ Z₀ ∧
      X₀ + Y₀ = D * d ∧ x₃ + y₃ = d ∧
      x₃ ^ 3 + y₃ ^ 3 + z₃ ^ 3 = n := by
  have hcop3D : IsCoprime (3 : ℤ) D := isCoprime_three_of_not_dvd h3
  have hD6_mod9 : D ^ 6 ≡ 1 [ZMOD 9] := pow_six_mod_nine h3
  rcases Int.even_or_odd D with ⟨D₀, hD₀⟩ | hodd
  · -- D even, 3 ∤ D: take W₀ = 1, 3*k ≡ 1 mod (2D) and k ≡ -1 mod 3.
    have hD_eq : D = 2 * D₀ := by omega
    have h32 : IsCoprime (3 : ℤ) 2 := ⟨1, -1, by norm_num⟩
    have hcop3_2D : IsCoprime (3 : ℤ) (2 * D) := h32.mul_right hcop3D
    obtain ⟨a, b, hab⟩ := id hcop3_2D
    -- a * 3 + b * (2 * D) = 1. Take k = a + 2 * D * m with m = b * (-1 - a).
    let m : ℤ := b * (-1 - a)
    let k : ℤ := a + 2 * D * m
    have hk_mod3 : k ≡ -1 [ZMOD 3] := by
      refine Int.modEq_iff_dvd.mpr ⟨a * (-1 - a), ?_⟩
      dsimp only [k, m]
      linear_combination (1 + a) * hab
    let t₀ : ℤ := 3 * m - b
    have h3k : 3 * k = 1 + 2 * D * t₀ := by
      dsimp only [k, t₀]
      linear_combination hab
    let v : ℤ := 3 * k
    let q : ℤ := 1 - 3 * v
    let d : ℤ := 4 * D₀ ^ 2 * k
    let X₀ : ℤ := 4 * D₀ ^ 3 * k - 3 * (1 + 3 * D * t₀)
    let Y₀ : ℤ := 4 * D₀ ^ 3 * k + 3 * (1 + 3 * D * t₀)
    let Z₀ : ℤ := D * q
    let x₃ : ℤ := 2 * D₀ ^ 2 * k + 9 * t₀ * (6 * v ^ 3 - 12 * v ^ 2 + 6 * v - 1)
    let y₃ : ℤ := 2 * D₀ ^ 2 * k - 9 * t₀ * (6 * v ^ 3 - 12 * v ^ 2 + 6 * v - 1)
    let z₃ : ℤ := -9 * v ^ 3 + 18 * v ^ 2 - 9 * v + 1
    let n : ℤ := 16 * D₀ ^ 6 * k ^ 3 + (1 + 3 * D * t₀) ^ 2 * (1 - 6 * D * t₀)
    refine ⟨n, X₀, Y₀, Z₀, x₃, y₃, z₃, d, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- n ≡ 3 [ZMOD 9]
      have hk3 : k ^ 3 ≡ (-1) ^ 3 [ZMOD 9] := cube_mod_nine_of_mod_three hk_mod3
      have h4n : 4 * n ≡ D ^ 6 * k ^ 3 + 4 [ZMOD 9] := by
        refine Int.modEq_iff_dvd.mpr ⟨12 * (D * t₀) ^ 2 + 24 * (D * t₀) ^ 3, ?_⟩
        dsimp only [n]; rw [hD_eq]; ring
      have h4n' : 4 * n ≡ 3 [ZMOD 9] :=
        h4n.trans (by
          have := (hD6_mod9.mul hk3).add_right 4
          simpa using this)
      have h7 : 7 * (4 * n) ≡ 7 * 3 [ZMOD 9] := h4n'.mul_left 7
      have h28 : 7 * (4 * n) ≡ n [ZMOD 9] := Int.modEq_iff_dvd.mpr ⟨-3 * n, by ring⟩
      have h21 : (7 * 3 : ℤ) ≡ 3 [ZMOD 9] := by decide
      exact (h28.symm.trans h7).trans h21
    · -- IsCoprime n D (n ≡ 1 mod D)
      apply isCoprime_of_mod_eq_one
      refine ⟨8 * D₀ ^ 5 * k ^ 3 - 27 * D * t₀ ^ 2 - 54 * D ^ 2 * t₀ ^ 3, ?_⟩
      dsimp only [n]; rw [hD_eq]; ring
    · -- X₀³ + Y₀³ + Z₀³ = D³ n
      have hbi := tripling_branch2_identities D k 1 (2 * t₀) (by linarith)
      have h1 := hbi.1
      have hX : D ^ 3 * k + 3 * (1 - 3 * (3 * k * 1 ^ 2)) * 1 = 2 * X₀ := by
        dsimp only [X₀]; rw [hD_eq] at h3k ⊢; linear_combination -9 * h3k
      have hY : D ^ 3 * k - 3 * (1 - 3 * (3 * k * 1 ^ 2)) * 1 = 2 * Y₀ := by
        dsimp only [Y₀]; rw [hD_eq] at h3k ⊢; linear_combination 9 * h3k
      have hZ : 2 * (D * (1 - 3 * (3 * k * 1 ^ 2))) = 2 * Z₀ := by
        dsimp only [Z₀, q, v]; ring
      have hN : (D ^ 2 * k) ^ 3 + (1 - 3 * (3 * k * 1 ^ 2)) ^ 2 * (4 - 3 * (3 * k * 1 ^ 2)) = 4 * n := by
        have hv1 : 1 - 3 * (3 * k * 1 ^ 2) = -2 * (1 + 3 * D * t₀) := by linarith
        have hv2 : 4 - 3 * (3 * k * 1 ^ 2) = 1 - 6 * D * t₀ := by linarith
        rw [hv1, hv2]
        dsimp only [n]; rw [hD_eq]; ring
      rw [hX, hY, hZ, hN] at h1
      have h8 : 8 * (X₀ ^ 3 + Y₀ ^ 3 + Z₀ ^ 3) = 8 * (D ^ 3 * n) := by
        have h1' : (2 * X₀) ^ 3 + (2 * Y₀) ^ 3 + (2 * Z₀) ^ 3 = 2 * D ^ 3 * (4 * n) := h1
        clear h1 hX hY hZ hN hbi
        linear_combination h1'
      omega
    · -- IsCoprime X₀ D (X₀ ≡ -3 mod D)
      have h3m : D ∣ X₀ + 3 := ⟨2 * D₀ ^ 2 * k - 9 * t₀, by dsimp only [X₀]; rw [hD_eq]; ring⟩
      obtain ⟨u, v', huv⟩ := hcop3D.neg_left
      obtain ⟨r, hr⟩ := h3m
      exact ⟨u, v' - u * r, by linear_combination huv + u * hr⟩
    · -- IsCoprime Y₀ D (Y₀ ≡ 3 mod D)
      have h3m : D ∣ Y₀ - 3 := ⟨2 * D₀ ^ 2 * k + 9 * t₀, by dsimp only [Y₀]; rw [hD_eq]; ring⟩
      obtain ⟨u, v', huv⟩ := hcop3D
      obtain ⟨r, hr⟩ := h3m
      exact ⟨u, v' - u * r, by linear_combination huv + u * hr⟩
    · exact dvd_mul_right D q
    · dsimp only [X₀, Y₀, d]; rw [hD_eq]; ring
    · dsimp only [x₃, y₃, d]; ring
    · have hbi := tripling_branch2_identities D k 1 (2 * t₀) (by linarith)
      have h2 := hbi.2
      have hx : D ^ 2 * k + 9 * 1 * (2 * t₀) * (6 * (3 * k * 1 ^ 2) ^ 3 -
          12 * (3 * k * 1 ^ 2) ^ 2 + 6 * (3 * k * 1 ^ 2) - 1) = 2 * x₃ := by
        dsimp only [x₃, v]; rw [hD_eq]; ring
      have hy : D ^ 2 * k - 9 * 1 * (2 * t₀) * (6 * (3 * k * 1 ^ 2) ^ 3 -
          12 * (3 * k * 1 ^ 2) ^ 2 + 6 * (3 * k * 1 ^ 2) - 1) = 2 * y₃ := by
        dsimp only [y₃, v]; rw [hD_eq]; ring
      have hz : -9 * (3 * k * 1 ^ 2) ^ 3 + 18 * (3 * k * 1 ^ 2) ^ 2 - 9 * (3 * k * 1 ^ 2) + 1 = z₃ := by
        dsimp only [z₃, v]; ring
      have hN : (D ^ 2 * k) ^ 3 + (1 - 3 * (3 * k * 1 ^ 2)) ^ 2 * (4 - 3 * (3 * k * 1 ^ 2)) = 4 * n := by
        have hv1 : 1 - 3 * (3 * k * 1 ^ 2) = -2 * (1 + 3 * D * t₀) := by linarith
        have hv2 : 4 - 3 * (3 * k * 1 ^ 2) = 1 - 6 * D * t₀ := by linarith
        rw [hv1, hv2]
        dsimp only [n]; rw [hD_eq]; ring
      rw [hx, hy, hz, hN] at h2
      exact cancel_eight_cubes h2
  · -- D odd, 3 ∤ D: take W₀ = 2, k = 2 * k₁ with 24 * k₁ ≡ 1 mod D and 2 * k₁ ≡ -1 mod 3.
    have hcop2D : IsCoprime (2 : ℤ) D := by
      rcases hodd with ⟨r, hr⟩
      exact ⟨-r, 1, by linarith⟩
    have hcop8D : IsCoprime (8 : ℤ) D := by
      simpa [show (8 : ℤ) = 2 ^ 3 by norm_num] using hcop2D.pow_left (m := 3)
    have hcop24D : IsCoprime (24 : ℤ) D := by
      simpa [show (24 : ℤ) = 3 * 8 by norm_num] using hcop3D.mul_left hcop8D
    obtain ⟨a₀, b₀, hab⟩ := id hcop24D
    obtain ⟨a₃, b₃, h3D⟩ := id hcop3D
    -- a₃ * 3 + b₃ * D = 1. Set k₁ = a₀ + D * (b₃ * (1 - a₀)) so 24*k₁ ≡ 1 mod D and 2*k₁ ≡ -1 mod 3.
    let m : ℤ := b₃ * (1 - a₀)
    let k₁ : ℤ := a₀ + D * m
    let k : ℤ := 2 * k₁
    have hk_mod3 : k ≡ -1 [ZMOD 3] := by
      refine Int.modEq_iff_dvd.mpr ⟨2 * a₃ * (1 - a₀) - 1, ?_⟩
      dsimp only [k, k₁, m]
      linear_combination -2 * (1 - a₀) * h3D
    let t : ℤ := -b₀ + 24 * m
    have ht : D * t = 24 * k₁ - 1 := by dsimp only [t, k₁]; linear_combination -hab
    let v : ℤ := 24 * k₁
    let q : ℤ := 1 - 3 * v
    let d : ℤ := 2 * D ^ 2 * k₁
    let X₀ : ℤ := D ^ 3 * k₁ + 3 * q
    let Y₀ : ℤ := D ^ 3 * k₁ - 3 * q
    let Z₀ : ℤ := D * q
    let x₃ : ℤ := D ^ 2 * k₁ + 9 * t * (6 * v ^ 3 - 12 * v ^ 2 + 6 * v - 1)
    let y₃ : ℤ := D ^ 2 * k₁ - 9 * t * (6 * v ^ 3 - 12 * v ^ 2 + 6 * v - 1)
    let z₃ : ℤ := -9 * v ^ 3 + 18 * v ^ 2 - 9 * v + 1
    let n : ℤ := 2 * D ^ 6 * k₁ ^ 3 + (1 - 72 * k₁) ^ 2 * (1 - 18 * k₁)
    refine ⟨n, X₀, Y₀, Z₀, x₃, y₃, z₃, d, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- n ≡ 3 [ZMOD 9]
      have hk3 : k ^ 3 ≡ (-1) ^ 3 [ZMOD 9] := cube_mod_nine_of_mod_three hk_mod3
      have h4n : 4 * n ≡ D ^ 6 * k ^ 3 + 4 [ZMOD 9] := by
        refine Int.modEq_iff_dvd.mpr ⟨4 * (10368 * k₁ ^ 3 - 864 * k₁ ^ 2 + 18 * k₁), ?_⟩
        dsimp only [n, k]; ring
      have h4n' : 4 * n ≡ 3 [ZMOD 9] :=
        h4n.trans (by
          have := (hD6_mod9.mul hk3).add_right 4
          simpa using this)
      have h7 : 7 * (4 * n) ≡ 7 * 3 [ZMOD 9] := h4n'.mul_left 7
      have h28 : 7 * (4 * n) ≡ n [ZMOD 9] := Int.modEq_iff_dvd.mpr ⟨-3 * n, by ring⟩
      have h21 : (7 * 3 : ℤ) ≡ 3 [ZMOD 9] := by decide
      exact (h28.symm.trans h7).trans h21
    · -- IsCoprime n D (4*(n-1) divisible by D)
      have h4 : 4 * (n - 1) = D * (8 * D ^ 5 * k₁ ^ 3 - 27 * D * t ^ 2 - 27 * D ^ 2 * t ^ 3) := by
        have hv_eq : 24 * k₁ = 1 + D * t := by linarith
        have h4n : 4 * n = 8 * D ^ 6 * k₁ ^ 3 + (1 - 3 * (24 * k₁)) ^ 2 * (4 - 3 * (24 * k₁)) := by
          dsimp only [n]; ring
        rw [hv_eq] at h4n
        linarith [show (1 - 3 * (1 + D * t)) ^ 2 * (4 - 3 * (1 + D * t)) =
          4 - 27 * D ^ 2 * t ^ 2 - 27 * D ^ 3 * t ^ 3 by ring]
      have hcop4 : IsCoprime D 4 := by
        simpa [show (4 : ℤ) = 2 ^ 2 by norm_num] using hcop2D.symm.pow_right (n := 2)
      exact isCoprime_of_mod_eq_one (hcop4.dvd_of_dvd_mul_left ⟨_, h4⟩)
    · dsimp only [X₀, Y₀, Z₀, n, q, v]; ring
    · -- IsCoprime X₀ D (X₀ ≡ -6 mod D)
      have h6 : D ∣ X₀ + 6 := ⟨D ^ 2 * k₁ - 9 * t, by dsimp only [X₀, q, v]; linarith⟩
      have hcop6 : IsCoprime (-6 : ℤ) D := by
        simpa [show (-6 : ℤ) = -(2 * 3) by norm_num] using (hcop2D.mul_left hcop3D).neg_left
      obtain ⟨u', v', huv⟩ := hcop6
      obtain ⟨r, hr⟩ := h6
      exact ⟨u', v' - u' * r, by linear_combination huv + u' * hr⟩
    · -- IsCoprime Y₀ D (Y₀ ≡ 6 mod D)
      have h6 : D ∣ Y₀ - 6 := ⟨D ^ 2 * k₁ + 9 * t, by dsimp only [Y₀, q, v]; linarith⟩
      have hcop6 : IsCoprime (6 : ℤ) D := by
        simpa [show (6 : ℤ) = 2 * 3 by norm_num] using hcop2D.mul_left hcop3D
      obtain ⟨u', v', huv⟩ := hcop6
      obtain ⟨r, hr⟩ := h6
      exact ⟨u', v' - u' * r, by linear_combination huv + u' * hr⟩
    · exact dvd_mul_right D q
    · dsimp only [X₀, Y₀, d]; ring
    · dsimp only [x₃, y₃, d]; ring
    · have hbi := tripling_branch2_identities D k 2 t (by dsimp only [k]; linarith)
      have h2 := hbi.2
      have hx : D ^ 2 * k + 9 * 2 * t * (6 * (3 * k * 2 ^ 2) ^ 3 -
          12 * (3 * k * 2 ^ 2) ^ 2 + 6 * (3 * k * 2 ^ 2) - 1) = 2 * x₃ := by
        dsimp only [x₃, k, v]; ring
      have hy : D ^ 2 * k - 9 * 2 * t * (6 * (3 * k * 2 ^ 2) ^ 3 -
          12 * (3 * k * 2 ^ 2) ^ 2 + 6 * (3 * k * 2 ^ 2) - 1) = 2 * y₃ := by
        dsimp only [y₃, k, v]; ring
      have hz : -9 * (3 * k * 2 ^ 2) ^ 3 + 18 * (3 * k * 2 ^ 2) ^ 2 -
          9 * (3 * k * 2 ^ 2) + 1 = z₃ := by
        dsimp only [z₃, k, v]; ring
      have hN : (D ^ 2 * k) ^ 3 + (1 - 3 * (3 * k * 2 ^ 2)) ^ 2 * (4 - 3 * (3 * k * 2 ^ 2)) = 4 * n := by
        dsimp only [n, k]; ring
      rw [hx, hy, hz, hN] at h2
      exact cancel_eight_cubes h2

/-- **Full Admissible Mod-9 Coverage Theorem**:
For **every** integer `D ≥ 2` with `3 ∤ D` and **every** admissible residue `r ∈ {0, 1, 2, 3, 6, 7, 8}`,
there exists a coprime target `n ≡ r [ZMOD 9]` with `IsCoprime n D` admitting genuine primitive
denominator-`D` cancellation via fixed-pair-sum elliptic tripling `3P`. -/
theorem all_seven_mod9_classes_tripling (D : ℤ) (hD : 2 ≤ D) (h3 : ¬ (3 : ℤ) ∣ D)
    (r : ℤ) (hr : ¬ (r ≡ 4 [ZMOD 9] ∨ r ≡ 5 [ZMOD 9])) :
    ∃ (n X₀ Y₀ Z₀ x₃ y₃ z₃ d : ℤ),
      n ≡ r [ZMOD 9] ∧
      IsCoprime n D ∧
      X₀ ^ 3 + Y₀ ^ 3 + Z₀ ^ 3 = D ^ 3 * n ∧
      IsCoprime X₀ D ∧ IsCoprime Y₀ D ∧ D ∣ Z₀ ∧
      X₀ + Y₀ = D * d ∧ x₃ + y₃ = d ∧
      x₃ ^ 3 + y₃ ^ 3 + z₃ ^ 3 = n := by
  have hmod : r % 9 = 0 ∨ r % 9 = 1 ∨ r % 9 = 2 ∨ r % 9 = 3 ∨
      r % 9 = 6 ∨ r % 9 = 7 ∨ r % 9 = 8 := by
    have h4 : r % 9 ≠ 4 := fun h => hr (Or.inl (Int.ModEq.symm (by rw [Int.ModEq]; omega)))
    have h5 : r % 9 ≠ 5 := fun h => hr (Or.inr (Int.ModEq.symm (by rw [Int.ModEq]; omega)))
    omega
  have hr_eq : ∀ a : ℤ, 0 ≤ a → a < 9 → r % 9 = a → (a ≡ r [ZMOD 9]) := fun a ha0 ha9 ha => by
    rw [Int.ModEq, ha, Int.emod_eq_of_lt ha0 ha9]
  rcases hmod with h | h | h | h | h | h | h
  · -- r ≡ 0 (mod 9): Branch 3 with c = 0
    obtain ⟨n, X₀, Y₀, Z₀, x₃, y₃, z₃, d, hn, hc, h1, h2, h3', h4, h5, h6, h7⟩ :=
      branch3_class_witness D hD h3 0
    refine ⟨n, X₀, Y₀, Z₀, x₃, y₃, z₃, d, ?_, hc, h1, h2, h3', h4, h5, h6, h7⟩
    exact hn.trans (by rw [show (7 * 0 ^ 3 : ℤ) = 0 by norm_num]; exact hr_eq 0 (by omega) (by omega) h)
  · -- r ≡ 1 (mod 9): Branch 1
    obtain ⟨n, X₀, Y₀, Z₀, x₃, y₃, z₃, d, _, _, hc, hn, h1, h2, h3', h4, h5, h6, h7⟩ :=
      universal_cancellation_via_tripling D hD 0
    exact ⟨n, X₀, Y₀, Z₀, x₃, y₃, z₃, d, hn.trans (hr_eq 1 (by omega) (by omega) h), hc, h1, h2, h3', h4, h5, h6, h7⟩
  · -- r ≡ 2 (mod 9): Branch 3 with c = 2 (7 * 8 = 56 ≡ 2 mod 9)
    obtain ⟨n, X₀, Y₀, Z₀, x₃, y₃, z₃, d, hn, hc, h1, h2, h3', h4, h5, h6, h7⟩ :=
      branch3_class_witness D hD h3 2
    refine ⟨n, X₀, Y₀, Z₀, x₃, y₃, z₃, d, ?_, hc, h1, h2, h3', h4, h5, h6, h7⟩
    exact hn.trans ((show (7 * 2 ^ 3 : ℤ) ≡ 2 [ZMOD 9] by decide).trans (hr_eq 2 (by omega) (by omega) h))
  · -- r ≡ 3 (mod 9): Branch 2
    obtain ⟨n, X₀, Y₀, Z₀, x₃, y₃, z₃, d, hn, hc, h1, h2, h3', h4, h5, h6, h7⟩ :=
      branch2_three_mod9_witness D hD h3
    exact ⟨n, X₀, Y₀, Z₀, x₃, y₃, z₃, d, hn.trans (hr_eq 3 (by omega) (by omega) h), hc, h1, h2, h3', h4, h5, h6, h7⟩
  · -- r ≡ 6 (mod 9): negation of Branch 2
    obtain ⟨n, X₀, Y₀, Z₀, x₃, y₃, z₃, d, hn, hc, h1, h2, h3', h4, h5, h6, h7⟩ :=
      branch2_three_mod9_witness D hD h3
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := neg_cancellation_witness h1 h2 h3' hc h4 h5 h6 h7
    refine ⟨-n, -X₀, -Y₀, -Z₀, -x₃, -y₃, -z₃, -d, ?_, e4, e1, e2, e3, e5, e6, e7, e8⟩
    exact (hn.neg).trans ((show (-3 : ℤ) ≡ 6 [ZMOD 9] by decide).trans (hr_eq 6 (by omega) (by omega) h))
  · -- r ≡ 7 (mod 9): Branch 3 with c = 1
    obtain ⟨n, X₀, Y₀, Z₀, x₃, y₃, z₃, d, hn, hc, h1, h2, h3', h4, h5, h6, h7⟩ :=
      branch3_class_witness D hD h3 1
    refine ⟨n, X₀, Y₀, Z₀, x₃, y₃, z₃, d, ?_, hc, h1, h2, h3', h4, h5, h6, h7⟩
    exact hn.trans (by rw [show (7 * 1 ^ 3 : ℤ) = 7 by norm_num]; exact hr_eq 7 (by omega) (by omega) h)
  · -- r ≡ 8 (mod 9): negation of Branch 1
    obtain ⟨n, X₀, Y₀, Z₀, x₃, y₃, z₃, d, _, _, hc, hn, h1, h2, h3', h4, h5, h6, h7⟩ :=
      universal_cancellation_via_tripling D hD 0
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := neg_cancellation_witness h1 h2 h3' hc h4 h5 h6 h7
    refine ⟨-n, -X₀, -Y₀, -Z₀, -x₃, -y₃, -z₃, -d, ?_, e4, e1, e2, e3, e5, e6, e7, e8⟩
    exact (hn.neg).trans ((show (-1 : ℤ) ≡ 8 [ZMOD 9] by decide).trans (hr_eq 8 (by omega) (by omega) h))

/- ### Fixed-pair-sum doubling (`2P`): constructive family and sharp 3-adic obstruction -/

/-- Constructive fixed-pair-sum doubling family: for any odd `D` dividing
`1 + 6 d₀² W t³ + 6 d₀⁴ W² t⁶` with `D d₀ ≡ W (mod 2)`, doubling `P` on `C_{n, D² d₀}`
cancels `D` to give an exact integral solution. -/
theorem pairSum_doubling_cancellation (D d₀ W t M : ℤ)
    (hdiv : D * M = 1 + 6 * d₀ ^ 2 * W * t ^ 3 + 6 * d₀ ^ 4 * W ^ 2 * t ^ 6)
    (hpar : (D * d₀ - W) % 2 = 0) (hodd : D % 2 = 1 ∨ D % 2 = -1) :
    let X₀ := (D ^ 3 * d₀ + W) / 2
    let Y₀ := (D ^ 3 * d₀ - W) / 2
    let Z₀ := D * d₀ * W * t
    let x₂ := (D ^ 2 * d₀ - W * M) / 2
    let y₂ := (D ^ 2 * d₀ + W * M) / 2
    let z₂ := -d₀ * W * t * (2 + 3 * d₀ ^ 2 * W * t ^ 3)
    let n := (d₀ * (D ^ 6 * d₀ ^ 2 + 3 * W ^ 2 + 4 * d₀ ^ 2 * W ^ 3 * t ^ 3)) / 4
    X₀ ^ 3 + Y₀ ^ 3 + Z₀ ^ 3 = D ^ 3 * n ∧
    x₂ ^ 3 + y₂ ^ 3 + z₂ ^ 3 = n := by
  have hD_odd : Odd D := by
    rcases hodd with h | h <;> [exact ⟨D / 2, by omega⟩; exact ⟨D / 2 - 1, by omega⟩]
  obtain ⟨rD, hrD⟩ := hD_odd
  have hM_odd : Odd M := by
    rcases Int.even_or_odd M with ⟨rM, hrM⟩ | hMo
    · exfalso
      have h2 : (2 : ℤ) ∣ D * M := ⟨D * rM, by rw [hrM]; ring⟩
      rw [hdiv] at h2
      have : (2 : ℤ) ∣ 1 := by
        obtain ⟨q2, hq2⟩ := h2
        exact ⟨q2 - 3 * d₀ ^ 2 * W * t ^ 3 - 3 * d₀ ^ 4 * W ^ 2 * t ^ 6, by linarith⟩
      omega
    · exact hMo
  obtain ⟨rM, hrM⟩ := hM_odd
  have hpar0 : 2 ∣ D * d₀ - W := Int.dvd_of_emod_eq_zero hpar
  obtain ⟨q0, hq0⟩ := hpar0
  have hW_eq : W = D * d₀ - 2 * q0 := by linarith
  have hpar1 : 2 ∣ D ^ 3 * d₀ + W := by
    refine ⟨(4 * rD ^ 3 + 6 * rD ^ 2 + 2 * rD) * d₀ + q0 + W, ?_⟩
    rw [hW_eq, hrD]; ring
  have hpar2 : 2 ∣ D ^ 3 * d₀ - W := by
    refine ⟨(4 * rD ^ 3 + 6 * rD ^ 2 + 2 * rD) * d₀ + q0, ?_⟩
    rw [hW_eq, hrD]; ring
  have hpar3 : 2 ∣ D ^ 2 * d₀ - W * M := by
    refine ⟨(2 * rD ^ 2 + rD - (2 * rD + 1) * rM) * d₀ + (2 * rM + 1) * q0, ?_⟩
    rw [hW_eq, hrD, hrM]; ring
  have hpar4 : 2 ∣ D ^ 2 * d₀ + W * M := by
    obtain ⟨q3, hq3⟩ := hpar3
    refine ⟨q3 + W * M, by linarith⟩
  have hparn : 4 ∣ d₀ * (D ^ 6 * d₀ ^ 2 + 3 * W ^ 2 + 4 * d₀ ^ 2 * W ^ 3 * t ^ 3) := by
    obtain ⟨q1, hq1⟩ := hpar1
    obtain ⟨q2, hq2⟩ := hpar2
    have hsum : (2 * q1) ^ 3 + (2 * q2) ^ 3 = 2 * D ^ 3 * d₀ * (D ^ 6 * d₀ ^ 2 + 3 * W ^ 2) := by
      rw [← hq1, ← hq2]; ring
    have h4 : 4 ∣ D ^ 3 * (d₀ * (D ^ 6 * d₀ ^ 2 + 3 * W ^ 2)) := ⟨q1 ^ 3 + q2 ^ 3, by linarith⟩
    have hD3_odd : Odd (D ^ 3) := Odd.pow ⟨rD, hrD⟩
    have hcop : IsCoprime (D ^ 3) 4 := by
      rcases hD3_odd with ⟨r, hr⟩
      have h2 : IsCoprime (D ^ 3) 2 := ⟨1, -r, by linarith⟩
      simpa [show (4 : ℤ) = 2 ^ 2 by norm_num] using h2.pow_right (n := 2)
    have hdvd : 4 ∣ d₀ * (D ^ 6 * d₀ ^ 2 + 3 * W ^ 2) := hcop.symm.dvd_of_dvd_mul_left h4
    obtain ⟨qn, hqn⟩ := hdvd
    exact ⟨qn + d₀ ^ 3 * W ^ 3 * t ^ 3, by linarith⟩
  obtain ⟨X₀, hX₀⟩ := hpar1
  obtain ⟨Y₀, hY₀⟩ := hpar2
  obtain ⟨x₂, hx₂⟩ := hpar3
  obtain ⟨y₂, hy₂⟩ := hpar4
  obtain ⟨n, hn⟩ := hparn
  dsimp only
  rw [show (D ^ 3 * d₀ + W) / 2 = X₀ by omega,
      show (D ^ 3 * d₀ - W) / 2 = Y₀ by omega,
      show (D ^ 2 * d₀ - W * M) / 2 = x₂ by omega,
      show (D ^ 2 * d₀ + W * M) / 2 = y₂ by omega,
      show d₀ * (D ^ 6 * d₀ ^ 2 + 3 * W ^ 2 + 4 * d₀ ^ 2 * W ^ 3 * t ^ 3) / 4 = n by omega]
  constructor
  · have h8 : (2 * X₀) ^ 3 + (2 * Y₀) ^ 3 + (2 * (D * d₀ * W * t)) ^ 3 = 8 * (D ^ 3 * n) := by
      rw [← hX₀, ← hY₀]
      linear_combination 2 * D ^ 3 * hn
    linarith
  · have h8 : (2 * x₂) ^ 3 + (2 * y₂) ^ 3 + (2 * (-d₀ * W * t * (2 + 3 * d₀ ^ 2 * W * t ^ 3))) ^ 3 = 8 * n := by
      rw [← hx₂, ← hy₂]
      have hcube : (D ^ 2 * d₀ - W * M) ^ 3 + (D ^ 2 * d₀ + W * M) ^ 3 =
          2 * D ^ 6 * d₀ ^ 3 + 6 * d₀ * W ^ 2 * (D * M) ^ 2 := by ring
      rw [hcube, hdiv]
      linear_combination 2 * hn
    linarith

/-- **Sharp 3-Adic Obstruction for Fixed-Pair-Sum Doubling (`n ≡ 3, 6 mod 9`)**:
Suppose `n ≡ 3 [ZMOD 9]` or `n ≡ 6 [ZMOD 9]`, and `P = (x, y, z)` lies on `C_{n, d}` with
`x + y = d ∈ ℤ`, `z ∈ ℤ`, `x - y = W / D` (`W, D ∈ ℤ`, `D ≠ 0`, `IsCoprime W D`).
Then the elliptic double `2P` on `C_{n, d}` can **never** have both `z(2P) ∈ ℤ` and `w(2P) ∈ ℤ`
(equivalently, `3` always divides a reduced denominator of `2P` whenever `3 ∣ D` or `3 ∤ D`). -/
theorem pairSum_doubling_three_obstruction {n d W D z z₂ w₂ : ℤ}
    (hn : n ≡ 3 [ZMOD 9] ∨ n ≡ 6 [ZMOD 9])
    (hD : 1 < D) (hcop : IsCoprime W D) (hd : d ≠ 0) (hW : W ≠ 0)
    (heq : 4 * D ^ 2 * n = D ^ 2 * d ^ 3 + 3 * d * W ^ 2 + 4 * D ^ 2 * z ^ 3)
    (hz₂ : (d * W ^ 2) * (z₂ + 2 * z) = -3 * D ^ 2 * z ^ 4)
    (hw₂ : (D * d ^ 2 * W ^ 3) * w₂ = -(d ^ 2 * W ^ 4 + 6 * d * D ^ 2 * W ^ 2 * z ^ 3 + 6 * D ^ 4 * z ^ 6)) :
    False := by
  have h3n : (3 : ℤ) ∣ n := by
    rcases hn with h | h <;> rw [Int.ModEq] at h <;> omega
  have h9n : ¬ ((9 : ℤ) ∣ n) := by
    rcases hn with h | h <;> rw [Int.ModEq] at h <;> omega
  by_cases h3D : (3 : ℤ) ∣ D
  · -- Case 1: 3 ∣ D, so 3 ∤ W (by IsCoprime W D). Compare 3-adic valuations!
    have h3W : ¬ ((3 : ℤ) ∣ W) := fun hW3 => by
      obtain ⟨a, b, hab⟩ := hcop
      have : (3 : ℤ) ∣ 1 := by
        obtain ⟨q1, hq1⟩ := hW3; obtain ⟨q2, hq2⟩ := h3D
        exact ⟨a * q1 + b * q2, by linear_combination -hab + a * hq1 + b * hq2⟩
      omega
    -- Write D = 3^e * D', d = 3^a * d', z = 3^c * z' via Nat factorization!
    let e := D.natAbs.factorization 3
    let a := d.natAbs.factorization 3
    let c := z.natAbs.factorization 3
    have hp3 : Nat.Prime 3 := by decide
    have hD0 : D.natAbs ≠ 0 := by omega
    have hd0 : d.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hd
    have he1 : 1 ≤ e := by
      have h3D' : 3 ∣ D.natAbs := Int.natCast_dvd.mp h3D
      exact Nat.Prime.dvd_iff_one_le_factorization hp3 hD0 |>.mp h3D'
    have h3pow_dvd : ∀ (x : ℤ) (k : ℕ), (3 : ℤ) ^ k ∣ x ↔ 3 ^ k ∣ x.natAbs := fun x k => by
      simpa using (Int.natCast_dvd (m := 3 ^ k) (n := x))
    have h3W_ndvd : ¬ (3 ∣ W.natAbs) := fun h => h3W (Int.natCast_dvd.mpr h)
    have hW_fac : W.natAbs.factorization 3 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd h3W_ndvd
    have hfac_iff : ∀ {x : ℤ} (_ : x ≠ 0) (k : ℕ), (3 : ℤ) ^ k ∣ x ↔ k ≤ x.natAbs.factorization 3 := by
      intro x hx k
      rw [h3pow_dvd, hp3.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hx)]
    have hpow_dvd_lift : ∀ {x : ℤ} {k m : ℕ}, (3 : ℤ) ^ k ∣ x → (3 : ℤ) ^ (m * k) ∣ x ^ m := by
      intro x k m hxk
      have h := pow_dvd_pow_of_dvd hxk m
      rwa [← pow_mul, mul_comm] at h
    have hLHS_dvd : (3 : ℤ) ^ (2 * a + 1) ∣ D * d ^ 2 * W ^ 3 * w₂ := by
      have hDe : (3 : ℤ) ^ 1 ∣ D := by simpa using h3D
      have hda : (3 : ℤ) ^ a ∣ d := (hfac_iff hd a).mpr le_rfl
      have hda2 : (3 : ℤ) ^ (2 * a) ∣ d ^ 2 := hpow_dvd_lift hda
      have hmul := mul_dvd_mul hDe hda2
      rw [← pow_add, add_comm] at hmul
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hmul (W ^ 3)) w₂
    rw [hw₂, dvd_neg] at hLHS_dvd
    have hndvd_first : ¬ ((3 : ℤ) ^ (2 * a + 1) ∣ d ^ 2 * W ^ 4) := by
      have hne : d ^ 2 * W ^ 4 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hd) (pow_ne_zero 4 hW)
      rw [hfac_iff hne]
      have hnat : (d ^ 2 * W ^ 4).natAbs = d.natAbs ^ 2 * W.natAbs ^ 4 := by
        simp [Int.natAbs_mul, Int.natAbs_pow]
      rw [hnat, Nat.factorization_mul (pow_ne_zero 2 hd0) (pow_ne_zero 4 (Int.natAbs_ne_zero.mpr hW)),
        Finsupp.add_apply, Nat.factorization_pow, Nat.factorization_pow,
        Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, hW_fac]
      omega
    have hn0 : n ≠ 0 := fun h0 => h9n (by simp [h0])
    have hn_fac : n.natAbs.factorization 3 = 1 := by
      have h1 : 1 ≤ n.natAbs.factorization 3 :=
        (Nat.Prime.dvd_iff_one_le_factorization hp3 (Int.natAbs_ne_zero.mpr hn0)).mp (Int.natCast_dvd.mp h3n)
      have h2 : ¬ (2 ≤ n.natAbs.factorization 3) := fun hle =>
        h9n ((hfac_iff hn0 2).mpr hle)
      omega
    by_cases hz0 : z = 0
    · simp [hz0] at hLHS_dvd
      exact hndvd_first hLHS_dvd
    · have hle_ac : a ≤ 2 * e + 3 * c := by
        by_contra hgt
        push Not at hgt
        have h4fac : (4 : ℕ).factorization 3 = 0 :=
          Nat.factorization_eq_zero_of_not_dvd (by decide)
        by_cases hc0 : c = 0
        · have hDe : (3 : ℤ) ^ e ∣ D := (hfac_iff (by omega) e).mpr le_rfl
          have hda : (3 : ℤ) ^ a ∣ d := (hfac_iff hd a).mpr le_rfl
          have hD2 : (3 : ℤ) ^ (2 * e) ∣ D ^ 2 := hpow_dvd_lift hDe
          have h1 : (3 : ℤ) ^ (2 * e + 1) ∣ 4 * D ^ 2 * n := by
            have hm : (3 : ℤ) ^ (2 * e + 1) ∣ D ^ 2 * n := by
              rw [pow_succ]; exact mul_dvd_mul hD2 h3n
            rw [show 4 * D ^ 2 * n = 4 * (D ^ 2 * n) by ring]
            exact dvd_mul_of_dvd_right hm 4
          have h2 : (3 : ℤ) ^ (2 * e + 1) ∣ D ^ 2 * d ^ 3 := by
            have hd1 : (3 : ℤ) ^ 1 ∣ d ^ 3 := dvd_trans (pow_dvd_pow (3 : ℤ) (by omega : 1 ≤ a))
              (dvd_pow hda (by decide : 3 ≠ 0))
            simpa [pow_succ] using mul_dvd_mul hD2 hd1
          have h3t : (3 : ℤ) ^ (2 * e + 1) ∣ 3 * d * W ^ 2 := by
            have hd2e : (3 : ℤ) ^ (2 * e) ∣ d := dvd_trans (pow_dvd_pow (3 : ℤ) (by omega : 2 * e ≤ a)) hda
            have hm : (3 : ℤ) ^ (2 * e + 1) ∣ 3 * d := by
              rw [pow_succ, mul_comm _ (3 : ℤ)]; exact mul_dvd_mul (dvd_refl 3) hd2e
            exact dvd_mul_of_dvd_left hm (W ^ 2)
          have h4z : (3 : ℤ) ^ (2 * e + 1) ∣ 4 * D ^ 2 * z ^ 3 := by
            have hsub : 4 * D ^ 2 * z ^ 3 = 4 * D ^ 2 * n - D ^ 2 * d ^ 3 - 3 * d * W ^ 2 := by linarith
            rw [hsub]
            exact dvd_sub (dvd_sub h1 h2) h3t
          have hne : 4 * D ^ 2 * z ^ 3 ≠ 0 :=
            mul_ne_zero (mul_ne_zero (by decide) (pow_ne_zero 2 (by omega))) (pow_ne_zero 3 hz0)
          rw [hfac_iff hne] at h4z
          have hnat : (4 * D ^ 2 * z ^ 3).natAbs = 4 * D.natAbs ^ 2 * z.natAbs ^ 3 := by
            simp [Int.natAbs_mul, Int.natAbs_pow]
          rw [hnat, Nat.factorization_mul (mul_ne_zero (by decide) (pow_ne_zero 2 hD0))
            (pow_ne_zero 3 (Int.natAbs_ne_zero.mpr hz0)),
            Nat.factorization_mul (by decide) (pow_ne_zero 2 hD0)] at h4z
          simp only [Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at h4z
          omega
        · have hDe : (3 : ℤ) ^ e ∣ D := (hfac_iff (by omega) e).mpr le_rfl
          have hda : (3 : ℤ) ^ a ∣ d := (hfac_iff hd a).mpr le_rfl
          have hzc : (3 : ℤ) ^ c ∣ z := (hfac_iff hz0 c).mpr le_rfl
          have hD2 : (3 : ℤ) ^ (2 * e) ∣ D ^ 2 := hpow_dvd_lift hDe
          have h1 : (3 : ℤ) ^ (2 * e + 2) ∣ D ^ 2 * d ^ 3 := by
            have hd2 : (3 : ℤ) ^ 2 ∣ d ^ 3 := dvd_trans (pow_dvd_pow (3 : ℤ) (by omega : 2 ≤ a))
              (dvd_pow hda (by decide : 3 ≠ 0))
            simpa [pow_add] using mul_dvd_mul hD2 hd2
          have h2 : (3 : ℤ) ^ (2 * e + 2) ∣ 3 * d * W ^ 2 := by
            have hd2e1 : (3 : ℤ) ^ (2 * e + 1) ∣ d := dvd_trans (pow_dvd_pow (3 : ℤ) (by omega : 2 * e + 1 ≤ a)) hda
            have hm : (3 : ℤ) ^ (2 * e + 2) ∣ 3 * d := by
              rw [show 2 * e + 2 = (2 * e + 1) + 1 by omega, pow_succ, mul_comm _ (3 : ℤ)]
              exact mul_dvd_mul (dvd_refl 3) hd2e1
            exact dvd_mul_of_dvd_left hm (W ^ 2)
          have h3t : (3 : ℤ) ^ (2 * e + 2) ∣ 4 * D ^ 2 * z ^ 3 := by
            have hz2 : (3 : ℤ) ^ 2 ∣ z ^ 3 :=
              dvd_trans (pow_dvd_pow (3 : ℤ) (by omega : 2 ≤ 3 * c)) (hpow_dvd_lift hzc)
            have hm : (3 : ℤ) ^ (2 * e + 2) ∣ D ^ 2 * z ^ 3 := by
              rw [pow_add]; exact mul_dvd_mul hD2 hz2
            rw [show 4 * D ^ 2 * z ^ 3 = 4 * (D ^ 2 * z ^ 3) by ring]
            exact dvd_mul_of_dvd_right hm 4
          have h4n : (3 : ℤ) ^ (2 * e + 2) ∣ 4 * D ^ 2 * n := by
            rw [heq]; exact dvd_add (dvd_add h1 h2) h3t
          have hne : 4 * D ^ 2 * n ≠ 0 := mul_ne_zero (mul_ne_zero (by decide) (pow_ne_zero 2 (by omega))) hn0
          rw [hfac_iff hne] at h4n
          have hnat : (4 * D ^ 2 * n).natAbs = 4 * D.natAbs ^ 2 * n.natAbs := by
            simp [Int.natAbs_mul, Int.natAbs_pow]
          rw [hnat, Nat.factorization_mul (mul_ne_zero (by decide) (pow_ne_zero 2 hD0))
            (Int.natAbs_ne_zero.mpr hn0),
            Nat.factorization_mul (by decide) (pow_ne_zero 2 hD0)] at h4n
          simp only [Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at h4n
          omega
      -- Now a ≤ 2*e + 3*c, so 3^(2*a + 1) divides BOTH 6*d*D²*W²*z³ and 6*D⁴*z⁶!
      have hDe : (3 : ℤ) ^ e ∣ D := (hfac_iff (by omega) e).mpr le_rfl
      have hda : (3 : ℤ) ^ a ∣ d := (hfac_iff hd a).mpr le_rfl
      have hzc : (3 : ℤ) ^ c ∣ z := (hfac_iff hz0 c).mpr le_rfl
      have hD2 : (3 : ℤ) ^ (2 * e) ∣ D ^ 2 := hpow_dvd_lift hDe
      have hD4 : (3 : ℤ) ^ (4 * e) ∣ D ^ 4 := hpow_dvd_lift hDe
      have hz3 : (3 : ℤ) ^ (3 * c) ∣ z ^ 3 := hpow_dvd_lift hzc
      have hz6 : (3 : ℤ) ^ (6 * c) ∣ z ^ 6 := hpow_dvd_lift hzc
      have hdvd_mid : (3 : ℤ) ^ (2 * a + 1) ∣ 6 * d * D ^ 2 * W ^ 2 * z ^ 3 := by
        have h3_6 : (3 : ℤ) ^ 1 ∣ 6 := ⟨2, by norm_num⟩
        have hmul : (3 : ℤ) ^ (1 + a + 2 * e + 3 * c) ∣ 6 * d * D ^ 2 * z ^ 3 := by
          simpa [pow_add, mul_assoc] using mul_dvd_mul (mul_dvd_mul (mul_dvd_mul h3_6 hda) hD2) hz3
        have hstep : (3 : ℤ) ^ (2 * a + 1) ∣ (3 : ℤ) ^ (1 + a + 2 * e + 3 * c) :=
          pow_dvd_pow 3 (by omega)
        have hre : 6 * d * D ^ 2 * W ^ 2 * z ^ 3 = (6 * d * D ^ 2 * z ^ 3) * W ^ 2 := by ring
        rw [hre]
        exact dvd_mul_of_dvd_left (dvd_trans hstep hmul) (W ^ 2)
      have hdvd_last : (3 : ℤ) ^ (2 * a + 1) ∣ 6 * D ^ 4 * z ^ 6 := by
        have h3_6 : (3 : ℤ) ^ 1 ∣ 6 := ⟨2, by norm_num⟩
        have hmul : (3 : ℤ) ^ (1 + 4 * e + 6 * c) ∣ 6 * D ^ 4 * z ^ 6 := by
          simpa [pow_add, mul_assoc] using mul_dvd_mul (mul_dvd_mul h3_6 hD4) hz6
        exact dvd_trans (pow_dvd_pow 3 (by omega)) hmul
      have hdvd_first : (3 : ℤ) ^ (2 * a + 1) ∣ d ^ 2 * W ^ 4 := by
        have hsub : d ^ 2 * W ^ 4 =
            (d ^ 2 * W ^ 4 + 6 * d * D ^ 2 * W ^ 2 * z ^ 3 + 6 * D ^ 4 * z ^ 6) -
            6 * d * D ^ 2 * W ^ 2 * z ^ 3 - 6 * D ^ 4 * z ^ 6 := by ring
        rw [hsub]
        exact dvd_sub (dvd_sub hLHS_dvd hdvd_mid) hdvd_last
      exact hndvd_first hdvd_first
  · -- Case 2: 3 ∤ D. Show 3 ∤ d, 3 ∤ z, 3 ∣ W, contradicting hz₂!
    have h3_dz : (3 : ℤ) ∣ d + z := by
      have hmod3 : (3 : ℤ) ∣ 4 * D ^ 2 * n := dvd_mul_of_dvd_right h3n _
      rw [heq] at hmod3
      have hdz : (3 : ℤ) ∣ D ^ 2 * (d ^ 3 + 4 * z ^ 3) := by
        have hsub : D ^ 2 * (d ^ 3 + 4 * z ^ 3) =
            (D ^ 2 * d ^ 3 + 3 * d * W ^ 2 + 4 * D ^ 2 * z ^ 3) - 3 * (d * W ^ 2) := by ring
        rw [hsub]
        exact dvd_sub hmod3 (dvd_mul_right 3 _)
      have hcop3D2 : IsCoprime (3 : ℤ) (D ^ 2) := (isCoprime_three_of_not_dvd h3D).pow_right (n := 2)
      have hdz' : (3 : ℤ) ∣ d ^ 3 + 4 * z ^ 3 := hcop3D2.dvd_of_dvd_mul_left hdz
      have hdz'' : (3 : ℤ) ∣ d ^ 3 + z ^ 3 := by
        have : d ^ 3 + z ^ 3 = (d ^ 3 + 4 * z ^ 3) - 3 * z ^ 3 := by ring
        rw [this]
        exact dvd_sub hdz' (dvd_mul_right 3 _)
      have hcube3 : ∀ x : ℤ, (3 : ℤ) ∣ x ^ 3 - x := fun x => by
        have hx : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
        rcases hx with h | h | h <;>
        · have hx' : x = 3 * (x / 3) + x % 3 := by omega
          rw [hx', h]
          exact ⟨9 * (x / 3) ^ 3 + 9 * (x % 3) * (x / 3) ^ 2 + (3 * (x % 3) ^ 2 - 1) * (x / 3) +
            ((x % 3) ^ 3 - (x % 3)) / 3, by rw [h]; ring⟩
      have hsum : d + z = (d ^ 3 + z ^ 3) - (d ^ 3 - d) - (z ^ 3 - z) := by ring
      rw [hsum]
      exact dvd_sub (dvd_sub hdz'' (hcube3 d)) (hcube3 z)
    have h3_ndvd_d : ¬ ((3 : ℤ) ∣ d) := by
      intro hd3
      have hz3 : (3 : ℤ) ∣ z := by
        obtain ⟨q1, hq1⟩ := h3_dz; obtain ⟨q2, hq2⟩ := hd3
        exact ⟨q1 - q2, by linarith⟩
      obtain ⟨qd, hqd⟩ := hd3
      obtain ⟨qz, hqz⟩ := hz3
      have h9lhs : (9 : ℤ) ∣ 4 * D ^ 2 * n := by
        rw [heq, hqd, hqz]
        refine ⟨3 * D ^ 2 * qd ^ 3 + qd * W ^ 2 + 12 * D ^ 2 * qz ^ 3, ?_⟩
        ring
      have hcop9 : IsCoprime (9 : ℤ) (4 * D ^ 2) := by
        have hcop3D : IsCoprime (3 : ℤ) D := isCoprime_three_of_not_dvd h3D
        have hcop3_4 : IsCoprime (3 : ℤ) 4 := ⟨-1, 1, by norm_num⟩
        have h3 : IsCoprime (3 : ℤ) (4 * D ^ 2) := hcop3_4.mul_right (hcop3D.pow_right (n := 2))
        simpa [show (9 : ℤ) = 3 ^ 2 by norm_num] using h3.pow_left (m := 2)
      exact h9n (hcop9.dvd_of_dvd_mul_left h9lhs)
    have h3_ndvd_z : ¬ ((3 : ℤ) ∣ z) := by
      intro hz3
      apply h3_ndvd_d
      obtain ⟨q1, hq1⟩ := h3_dz; obtain ⟨q2, hq2⟩ := hz3
      exact ⟨q1 - q2, by linarith⟩
    have h3W : (3 : ℤ) ∣ W := by
      by_contra h3W'
      obtain ⟨q, hq⟩ := h3_dz
      have hz_eq : z = -d + 3 * q := by linarith
      have h9sub : (9 : ℤ) ∣ 4 * D ^ 2 * n - 3 * d * (W ^ 2 - D ^ 2 * d ^ 2) := by
        rw [heq, hz_eq]
        refine ⟨4 * D ^ 2 * (d ^ 2 * q - 3 * d * q ^ 2 + 3 * q ^ 3), ?_⟩
        ring
      have hsq3 : ∀ x : ℤ, ¬ ((3 : ℤ) ∣ x) → (3 : ℤ) ∣ x ^ 2 - 1 := fun x hx => by
        have : x % 3 = 1 ∨ x % 3 = 2 := by omega
        rcases this with h | h <;>
        · have hx' : x = 3 * (x / 3) + x % 3 := by omega
          rw [hx', h]; refine ⟨3 * (x / 3) ^ 2 + 2 * (x % 3) * (x / 3) + ((x % 3) ^ 2 - 1) / 3, ?_⟩;
          rw [h]; ring
      have hW2 : (3 : ℤ) ∣ W ^ 2 - 1 := hsq3 W h3W'
      have hDd2 : (3 : ℤ) ∣ (D * d) ^ 2 - 1 := hsq3 (D * d) (fun h => by
        have hp3 : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
        rcases hp3.dvd_or_dvd h with h1 | h2
        · exact h3D h1
        · exact h3_ndvd_d h2)
      have h3diff : (3 : ℤ) ∣ W ^ 2 - D ^ 2 * d ^ 2 := by
        obtain ⟨q1, hq1⟩ := hW2; obtain ⟨q2, hq2⟩ := hDd2
        refine ⟨q1 - q2, ?_⟩; linarith [show (D * d) ^ 2 = D ^ 2 * d ^ 2 by ring]
      have h9term : (9 : ℤ) ∣ 3 * d * (W ^ 2 - D ^ 2 * d ^ 2) := by
        obtain ⟨q3, hq3⟩ := h3diff
        exact ⟨d * q3, by linear_combination 3 * d * hq3⟩
      have h9lhs : (9 : ℤ) ∣ 4 * D ^ 2 * n := by
        have := dvd_add h9sub h9term
        simpa using this
      have hcop9 : IsCoprime (9 : ℤ) (4 * D ^ 2) := by
        have hcop3D : IsCoprime (3 : ℤ) D := isCoprime_three_of_not_dvd h3D
        have hcop3_4 : IsCoprime (3 : ℤ) 4 := ⟨-1, 1, by norm_num⟩
        have h3 : IsCoprime (3 : ℤ) (4 * D ^ 2) := hcop3_4.mul_right (hcop3D.pow_right (n := 2))
        simpa [show (9 : ℤ) = 3 ^ 2 by norm_num] using h3.pow_left (m := 2)
      exact h9n (hcop9.dvd_of_dvd_mul_left h9lhs)
    -- Now 3 ∣ W => 9 ∣ W² => 9 ∣ -3 * D² * z⁴ (from hz₂) => 3 ∣ D² * z⁴, contradiction!
    obtain ⟨qW, hqW⟩ := h3W
    have h9rhs : (9 : ℤ) ∣ -3 * D ^ 2 * z ^ 4 := by
      rw [← hz₂, hqW]
      exact ⟨d * qW ^ 2 * (z₂ + 2 * z), by ring⟩
    obtain ⟨qr, hqr⟩ := h9rhs
    have h3Dz : (3 : ℤ) ∣ D ^ 2 * z ^ 4 := ⟨-qr, by linarith⟩
    have hp3 : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    rcases hp3.dvd_or_dvd h3Dz with h1 | h2
    · exact h3D (hp3.dvd_of_dvd_pow h1)
    · exact h3_ndvd_z (hp3.dvd_of_dvd_pow h2)

end ThreeCubesResearch.PairSumMultiplicationCancellation
