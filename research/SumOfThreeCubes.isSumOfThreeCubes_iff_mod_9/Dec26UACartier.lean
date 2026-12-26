import MonomialSectionCartier

/-! Cartier coefficients on u^6 = A - t^q and y^2 = x^3 + 432.
The finite checks do not use a formalization of the Jacobian argument. -/

namespace ThreeCubesResearch.UACartier
open MonomialSectionCartier

def coeff (p q i : ℕ) : ZMod p :=
  let k := (p - 1) * i / q
  (-1)^k * (binomial (5 * ((p-1)/6)) k : ℕ)

def elliptic (p : ℕ) : ZMod p :=
  (binomial ((p-1)/2) ((p-1)/3) : ℕ) * (432 : ZMod p)^((p-1)/6)

theorem coeff_4_13 :
    [coeff 13 4 1, coeff 13 4 3, elliptic 13] =
    [10, 3, 5] := by decide +kernel

theorem test_4_13 : ∀ x : ZMod 13,
    (10 * x^7 = 5 ∨ 3 * x^1 = 5) →
      x^6 = 12 := by decide +kernel

theorem coeff_4_37 :
    [coeff 37 4 1, coeff 37 4 3, elliptic 37] =
    [10, 10, 11] := by decide +kernel

theorem test_4_37 : ∀ x : ZMod 37,
    (10 * x^21 = 11 ∨ 10 * x^3 = 11) →
      x^18 = 1 := by decide +kernel

theorem coeff_5_61 :
    [coeff 61 5 1, coeff 61 5 2, coeff 61 5 3, coeff 61 5 4,
      elliptic 61] =
    [46, 39, 45, 5, 60] := by decide +kernel

theorem test_5_61 : ∀ x : ZMod 61,
    (46 * x^38 = 60 ∨ 39 * x^26 = 60 ∨ 45 * x^14 = 60 ∨
     5 * x^2 = 60) →
      x^30 = 1 := by decide +kernel

theorem coeff_5_181 :
    [coeff 181 5 1, coeff 181 5 2, coeff 181 5 3, coeff 181 5 4,
      elliptic 181] =
    [40, 151, 113, 51, 174] := by decide +kernel

theorem test_5_181 : ∀ x : ZMod 181,
    (40 * x^114 = 174 ∨ 151 * x^78 = 174 ∨ 113 * x^42 = 174 ∨
     51 * x^6 = 174) →
      x^90 = 180 := by decide +kernel

theorem coeff_9_19 :
    [coeff 19 9 1, coeff 19 9 4, coeff 19 9 7, elliptic 19] =
    [10, 13, 15, 7] := by decide +kernel

theorem test_9_19 : ∀ x : ZMod 19,
    (10 * x^13 = 7 ∨ 13 * x^7 = 7 ∨ 15 * x^1 = 7) →
      x^1 = 3 := by decide +kernel

theorem coeff_9_37 :
    [coeff 37 9 1, coeff 37 9 4, coeff 37 9 7, elliptic 37] =
    [25, 21, 28, 11] := by decide +kernel

theorem test_9_37 : ∀ x : ZMod 37,
    (25 * x^26 = 11 ∨ 21 * x^14 = 11 ∨ 28 * x^2 = 11) →
      x^2 = 7 := by decide +kernel

theorem coeff_12_13 :
    [coeff 13 12 1, coeff 13 12 7, elliptic 13] =
    [3, 10, 5] := by decide +kernel

theorem test_12_13 : ∀ x : ZMod 13,
    (3 * x^9 = 5 ∨ 10 * x^3 = 5) →
      False := by decide +kernel

theorem coeff_18_19 :
    [coeff 19 18 1, coeff 19 18 7, coeff 19 18 13, elliptic 19] =
    [4, 6, 9, 7] := by decide +kernel

theorem test_18_19 : ∀ x : ZMod 19,
    (4 * x^14 = 7 ∨ 6 * x^8 = 7 ∨ 9 * x^2 = 7) →
      x^6 = 11 := by decide +kernel

theorem coeff_18_37 :
    [coeff 37 18 1, coeff 37 18 7, coeff 37 18 13, elliptic 37] =
    [28, 21, 25, 11] := by decide +kernel

theorem test_18_37 : ∀ x : ZMod 37,
    (28 * x^28 = 11 ∨ 21 * x^16 = 11 ∨ 25 * x^4 = 11) →
      x^12 = 10 := by decide +kernel

theorem coeff_24_73 :
    [coeff 73 24 1, coeff 73 24 7, coeff 73 24 13, coeff 73 24 19,
      elliptic 73] =
    [17, 17, 17, 17, 66] := by decide +kernel

theorem test_24_73 : ∀ x : ZMod 73,
    (17 * x^57 = 66 ∨ 17 * x^39 = 66 ∨ 17 * x^21 = 66 ∨
     17 * x^3 = 66) →
      x^24 = 8 := by decide +kernel

theorem coeff_24_97 :
    [coeff 97 24 1, coeff 97 24 7, coeff 97 24 13, coeff 97 24 19,
      elliptic 97] =
    [92, 92, 92, 92, 78] := by decide +kernel

theorem test_24_97 : ∀ x : ZMod 97,
    (92 * x^76 = 78 ∨ 92 * x^52 = 78 ∨ 92 * x^28 = 78 ∨
     92 * x^4 = 78) →
      x^32 = 61 := by decide +kernel

theorem coeff_30_31 :
    [coeff 31 30 1, coeff 31 30 7, coeff 31 30 13, coeff 31 30 19,
      elliptic 31] =
    [6, 17, 12, 3, 4] := by decide +kernel

theorem test_30_31 : ∀ x : ZMod 31,
    (6 * x^24 = 4 ∨ 17 * x^18 = 4 ∨ 12 * x^12 = 4 ∨
     3 * x^6 = 4) →
      False := by decide +kernel

theorem coeff_60_61 :
    [coeff 61 60 1, coeff 61 60 7, coeff 61 60 13, coeff 61 60 19,
      coeff 61 60 31, coeff 61 60 37, coeff 61 60 43, coeff 61 60 49,
      elliptic 61] =
    [11, 50, 11, 50, 50, 11, 50, 11, 60] := by decide +kernel

theorem test_60_61 : ∀ x : ZMod 61,
    (11 * x^49 = 60 ∨ 50 * x^43 = 60 ∨ 11 * x^37 = 60 ∨
     50 * x^31 = 60 ∨ 50 * x^19 = 60 ∨ 11 * x^13 = 60 ∨
     50 * x^7 = 60 ∨ 11 * x^1 = 60) →
      x^30 = 60 := by decide +kernel

theorem coeff_60_181 :
    [coeff 181 60 1, coeff 181 60 7, coeff 181 60 13, coeff 181 60 19,
      coeff 181 60 31, coeff 181 60 37, coeff 181 60 43, coeff 181 60 49,
      elliptic 181] =
    [26, 26, 26, 26, 26, 26, 26, 26, 174] := by decide +kernel

theorem test_60_181 : ∀ x : ZMod 181,
    (26 * x^147 = 174 ∨ 26 * x^129 = 174 ∨ 26 * x^111 = 174 ∨
     26 * x^93 = 174 ∨ 26 * x^57 = 174 ∨ 26 * x^39 = 174 ∨
     26 * x^21 = 174 ∨ 26 * x^3 = 174) →
      x^90 = 1 := by decide +kernel

theorem class_nine : ∀ s : Fin 2, ∀ a b : Fin 18,
    ((-1)^(s:ℕ) * 2^(a:ℕ) * 3^(b:ℕ) : ZMod 19) = 3 →
    ((-1)^(s:ℕ) * 2^(a:ℕ) * 3^(b:ℕ) : ZMod 37)^2 = 7 →
    a = 10 ∧ ((s = 0 ∧ b = 3) ∨ (s = 1 ∧ b = 12)) := by decide +kernel

theorem class_eighteen : ∀ a b : Fin 3,
    (2^(a:ℕ) * 3^(b:ℕ) : ZMod 19)^6 = 11 →
    (2^(a:ℕ) * 3^(b:ℕ) : ZMod 37)^12 = 10 →
    a = 2 ∧ b = 0 := by decide +kernel

theorem class_twentyfour : ∀ a b : Fin 3,
    (2^(a:ℕ) * 3^(b:ℕ) : ZMod 73)^24 = 8 →
    (2^(a:ℕ) * 3^(b:ℕ) : ZMod 97)^32 = 61 →
    a = 2 ∧ b = 0 := by decide +kernel

theorem square_four : ∀ s a b : Fin 2,
    ((-1)^(s:ℕ) * 2^(a:ℕ) * 3^(b:ℕ) : ZMod 13)^6 = 12 →
    ((-1)^(s:ℕ) * 2^(a:ℕ) * 3^(b:ℕ) : ZMod 37)^18 ≠ 1 := by decide +kernel

theorem square_five_sixty : ∀ s a b c : Fin 2,
    (((-1)^(s:ℕ) * 2^(a:ℕ) * 3^(b:ℕ) * 5^(c:ℕ) : ZMod 61)^30 = 1 ↔
      ((-1)^(s:ℕ) * 2^(a:ℕ) * 3^(b:ℕ) * 5^(c:ℕ) : ZMod 181)^90 = 1) ∧
    (((-1)^(s:ℕ) * 2^(a:ℕ) * 3^(b:ℕ) * 5^(c:ℕ) : ZMod 61)^30 = 60 ↔
      ((-1)^(s:ℕ) * 2^(a:ℕ) * 3^(b:ℕ) * 5^(c:ℕ) : ZMod 181)^90 = 180) := by
  decide +kernel

#print axioms test_60_181
#print axioms class_nine
#print axioms square_five_sixty

end ThreeCubesResearch.UACartier
