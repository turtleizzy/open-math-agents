import Dec30QCReturnChord

/-! Lower bound of fourth degree for the primitive line tangent to both points of the rational chord. -/
namespace ThreeCubesResearch.QC

namespace Return
noncomputable section
open Stride FX.Mesh
variable {n D E H F L V B m l a b c d x y z t u w : ℤ} {A P M U v W : Vec}
variable {i j k r s : ℕ}
variable {α : Weights}

theorem Chord.good (h : Chord n D E z A P v) (nc : ∀ x : ℤ, x^3 ≠ n)
    (i : Fin 3) : Block.coeff A i ≠ 0 := by
  have nz : cube A ≠ 0 := by simpa [h.first,eq_comm] using Rotor.nocube_scale nc h.dn 0
  have ne (x : ℤ) : cube A-x^3 ≠ 0 :=
    sub_ne_zero.mpr fun e => Rotor.nocube_scale nc h.dn x (e.symm.trans h.first)
  exact mul_ne_zero (mul_ne_zero nz (ne _)) (ne _)

theorem Chord.quartic (h : Chord n D E z A P v) (nc : ∀ x : ℤ, x^3 ≠ n)
    (a : ∀ i, A i ≠ 0) (e : dot U v=1) (s : 1000 ≤ L) (c : sz A ≤ L)
    (l : W ≠ 0) (x : polar W A=0) (y : polar W P=0) :
    sz v^4 ≤ sz W*L^474 := by
  have g : cube A ≠ 0 := nonzero_cubes (a 0) (a 1) (a 2)
  have u := projective s c a (h.good nc) e h.tangent (transverse_ne l x g)
    (perpendicular h.tangent x (h.perp x y))
  have t : sz (cross W A) ≤ L*sz W*L := by
    have n := sz_nonneg W
    have p := sz_nonneg A
    have m : 2 ≤ L := by omega
    exact (cross_sz _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_right m n) c p
      (by positivity))
  have pl : 0 < L := by omega
  apply u.trans
  exact (mul_le_mul_of_nonneg_right t (show 0 ≤ L^472 by positivity)).trans_eq (by ring)

#print axioms Chord.good
#print axioms Chord.quartic

end
end Return

end ThreeCubesResearch.QC
