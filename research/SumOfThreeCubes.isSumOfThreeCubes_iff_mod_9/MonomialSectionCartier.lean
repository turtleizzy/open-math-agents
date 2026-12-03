import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-! Finite Cartier coefficient tests for the primitive orders 12 and 30. -/
namespace ThreeCubesResearch.MonomialSectionCartier

/-- Factorial evaluation avoids expanding the same Pascal triangle repeatedly. -/
def binomial (j k : ℕ) := j.factorial / (k.factorial * (j-k).factorial)

theorem binomial_eq_choose {k j : ℕ} (h : k≤j) : binomial j k=j.choose k :=
  (Nat.choose_eq_factorial_div_factorial h).symm

def row (p q i : ℕ) : ZMod p :=
  let k := (p-1)*i/q
  (-1)^k*(binomial (2*((p-1)/3)) k : ℕ)

def elliptic (p : ℕ) : ZMod p :=
  binomial (2*((p-1)/3)) ((p-1)/3)

theorem binomial_rows :
    ([row 13 12 1,row 13 12 7,elliptic 13]=[5,5,5]) ∧
    ([row 37 12 1,row 37 12 7,elliptic 37]=[11,11,11]) ∧
    ([row 31 30 1,row 31 30 7,row 31 30 13,row 31 30 19,elliptic 31]=[11,11,11,11,27]) ∧
    ([row 61 30 1,row 61 30 7,row 61 30 13,row 61 30 19,elliptic 61]=[48,48,48,48,60]) ∧
    ([row 181 30 1,row 181 30 7,row 181 30 13,row 181 30 19,elliptic 181]=[26,26,26,26,174]) := by
  decide +kernel

theorem order_twelve_local :
    (∀ x : ZMod 13, (5*x^7=5 ∨ 5*x=5) → x^4=1) ∧
    (∀ x : ZMod 37, (11*x^21=11 ∨ 11*x^3=11) → x^12=1) := by
  decide +kernel

theorem order_thirty_local :
    (∀ x : ZMod 31, (11*x^19=27 ∨ 11*x^13=27 ∨ 11*x^7=27 ∨ 11*x=27) → x^10=25) ∧
    (∀ x : ZMod 61, (48*x^38=60 ∨ 48*x^26=60 ∨ 48*x^14=60 ∨ 48*x^2=60) → x^20=47) ∧
    (∀ x : ZMod 181, (26*x^114=174 ∨ 26*x^78=174 ∨ 26*x^42=174 ∨ 26*x^6=174) → x^60=132) := by
  decide +kernel

theorem order_twelve_cube_class :
    ∀ a b : Fin 3,
      (2^(a:ℕ)*3^(b:ℕ) : ZMod 13)^4=1 →
      (2^(a:ℕ)*3^(b:ℕ) : ZMod 37)^12=1 →
      a=0 ∧ b=0 := by decide +kernel

theorem order_thirty_cube_class :
    ∀ a b c : Fin 3,
      (2^(a:ℕ)*3^(b:ℕ)*5^(c:ℕ) : ZMod 31)^10=25 →
      (2^(a:ℕ)*3^(b:ℕ)*5^(c:ℕ) : ZMod 61)^20=47 →
      (2^(a:ℕ)*3^(b:ℕ)*5^(c:ℕ) : ZMod 181)^60=132 →
      a=2 ∧ b=0 ∧ c=2 := by decide +kernel

end ThreeCubesResearch.MonomialSectionCartier
