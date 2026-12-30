import Dec29ICNLine
import Mathlib.Data.ZMod.Basic

/-! Local residues of the cubefree-level family at three and seven. -/

namespace ThreeCubesResearch.ICN.Line.RankThree

theorem integral_three :
    ∀ a b σ : ZMod 3, σ^2 = 1 → a*b*(a+b) = 2*σ → a = σ ∧ b = σ := by
  decide

variable {R : Type*} [CommRing R]

theorem expansion_three {σ : R} (hs : σ^2 = 1) (x y : R) :
    let a := σ+3*x
    let b := σ+3*y
    quad a b = 3*(1+3*(σ*(x+y)+quad x y)) ∧
    diff a b = 27*(x-y)*(σ+2*x+y)*(σ+x+2*y) := by
  dsimp only
  unfold quad diff
  constructor
  · linear_combination 3*hs
  · ring

theorem divide_three {q n c : R} :
    coeff (3*q) n c = 729*(-(n-c^3)*(q^3-n*c^3)) := by
  unfold coeff cut
  ring

theorem residue_three {n c σ : ZMod 9} (hn : n=3*σ) (hc : c^3 = -σ)
    (hs : σ^2 = 1) (t : ZMod 9) :
    n-c^3 = 4*σ ∧ -(n-c^3)*((1+3*t)^3-n*c^3) = 2*σ := by
  have ht : ∀ t : ZMod 9, (1+3*t)^3 = 1 := by decide
  rw [ht,hn,hc]
  constructor
  · ring
  · have h : (9:ZMod 9) = 0 := by decide
    linear_combination -12*σ*hs - 2*σ*h

theorem lift_three {σ ε : R} (hs : σ^2 = 1) (he : ε^2 = 1) :
    σ^3 + (2*ε)*(σ*ε)^3 = 3*σ ∧
    (-σ)^3 + (4*ε)*(σ*ε)^3 = 3*σ := by
  have he₄ : ε^4 = 1 := by rw [show 4 = 2*2 by decide,pow_mul,he,one_pow]
  constructor
  · linear_combination 3*σ*hs + 2*σ^3*he₄
  · linear_combination 3*σ*hs + 4*σ^3*he₄

theorem integral_seven :
    ∀ a b : ZMod 7,
      (a*b*(a+b) = 1 → -27*(2+1)*(quad a b ^ 3 + 27*2) = 1) ∧
      (a*b*(a+b) = 2 → -27*(3+1)*(quad a b ^ 3 + 27*3) = -2) := by
  decide

theorem lift_seven {σ : R} (hs : σ^2 = 1) :
    σ^3 + σ*1^3 = 2*σ ∧ σ^3 + (-2*σ)*(-1)^3 = 3*σ := by
  constructor <;> linear_combination σ*hs

#print axioms integral_three
#print axioms expansion_three
#print axioms divide_three
#print axioms residue_three
#print axioms lift_three
#print axioms integral_seven
#print axioms lift_seven

end ThreeCubesResearch.ICN.Line.RankThree
