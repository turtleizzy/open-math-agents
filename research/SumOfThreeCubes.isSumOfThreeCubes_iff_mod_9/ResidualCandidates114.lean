import CubeFreeResidual

/-! All remaining third coordinates in the certified cube-free cofactor
search are incompatible with an integer three-cube representation. -/

namespace ThreeCubesResearch.ResidualCandidates114
open CubeFreeResidual

def candidates : List ℤ := [-1302, -589, -146, -50, -46, -45, -44, -43, -42, -41, -40, -39, -38, -37, -36, -35, -34, -33, -32, -31, -30, -29, -28, -27, -26, -25, -24, -23, -22, -21, -20, -19, -18, -17, -16, -15, -14, -13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 104, 229]

private theorem checked : candidates.all (rejects 114)=true := by decide +kernel

theorem no_candidate {z : ℤ} (hz : z∈candidates) (x y : ℤ) : x^3+y^3+z^3≠114 :=
  excludes_list checked hz x y

/-- The external completeness input precisely specifies the output needed
from the binomial Thue solver. -/
theorem large_cofactor
    (complete : ∀ (m : ℕ) (z u : ℤ), 0<m → m≤100000 → CubeFree m →
      z^3+(m:ℤ)*u^3=114 → z∈candidates)
    {x y z : ℤ} (h : x^3+y^3+z^3=114) (hz : (114:ℤ)≠z^3) :
    ∃ m : ℕ, ∃ u : ℤ, 100000<m ∧ CubeFree m ∧ z^3+(m:ℤ)*u^3=114 := by
  obtain ⟨m,u,hm,_,hf,th⟩ := residual hz
  refine ⟨m,u,?_,hf,th⟩
  by_contra! small
  exact no_candidate (complete m z u hm small hf th) x y h

end ThreeCubesResearch.ResidualCandidates114
