import Dec30QCPivRows
import Mathlib.Data.Int.Interval

/-! One pair of twists works at every height on the nodal branch. -/
namespace ThreeCubesResearch.QC

namespace Piv

open NormGrid EisensteinResidual QuadraticAlgebra FX.Unitary Cox

variable {n k c r y z s : ℤ} {q : Eis} {A B : Vec ℤ} {E H : Vec Eis}


theorem menu_finite (n : ℤ) : {p : ℤ × Eis |
    (1 ≤ p.1 ∧ p.1 ≤ 6*|n|) ∧ (p.2 ≠ 0 ∧ p.2.norm ≤ twistBound n)}.Finite := by
  let D := twistBound n
  have f := Set.finite_Icc (-(2*D)) (2*D)
  apply Set.Finite.of_injOn (f:=fun p : ℤ × Eis => (p.1,p.2.re,p.2.im)) _ _
    ((Set.finite_Icc 1 (6*|n|)).prod (f.prod f))
  · rintro ⟨c,q⟩ ⟨h,_,b⟩
    change q.norm ≤ D at b
    rw [norm_formula] at b
    have u : 3*q.re^2 ≤ 4*D := by nlinarith [sq_nonneg (q.re-2*q.im)]
    have v : 3*q.im^2 ≤ 4*D := by nlinarith [sq_nonneg (q.im-2*q.re)]
    exact ⟨h,⟨by nlinarith,by nlinarith⟩,⟨by nlinarith,by nlinarith⟩⟩
  · intro a _ b _ e
    exact Prod.ext (congrArg (fun p : ℤ × ℤ × ℤ => p.1) e) (QuadraticAlgebra.ext
      (congrArg (fun p : ℤ × ℤ × ℤ => p.2.1) e)
      (congrArg (fun p : ℤ × ℤ × ℤ => p.2.2) e))

theorem fixed (hn : ¬∃ i : ℤ, i^3=n) :
    ∃ c q, ∀ L : ℤ, Fresh n c q L := by
  by_contra! bad
  choose l fail using bad
  obtain ⟨L,hL⟩ := ((menu_finite n).image (fun p => l p.1 p.2)).bddAbove
  have t := abs_nonneg L
  obtain ⟨c,q,h⟩ := rows hn (show 0 < |L|+1 by omega)
  apply fail c q
  have m : l c q ≤ L := by
    obtain ⟨r,y,z,t,A,B,E,H,p,_⟩ := h
    exact hL ⟨(c,q),⟨p.first,p.second⟩,rfl⟩
  exact h.weaken (by have := le_abs_self L; omega)

#print axioms menu_finite
#print axioms fixed

end Piv

end ThreeCubesResearch.QC
