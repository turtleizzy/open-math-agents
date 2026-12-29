import Dec29ICNHallBudget
import Dec29ICNHallZero

/-! Degree bounds after homogeneous cancellation in the moving Davenport chart. -/
namespace ThreeCubesResearch.ICN.Hall.Barrier
open Polynomial

theorem degree_bound {a w c r v g u : P} {m : ℕ}
    (ha : a ≠ 0) (hw : w ≠ 0) (hc : c ≠ 0) (hr : r ≠ 0) (hv : v ≠ 0)
    (hg : g ≠ 0) (hu : u ≠ 0)
    (ac : IsCoprime (a*g) c) (vw : IsCoprime v w)
    (hm : 0 < m) (hmv : v.natDegree + c.natDegree = w.natDegree + m)
    (hA : a.natDegree + g.natDegree = c.natDegree + 6*m)
    (rel : v^2 = g*r)
    (hz : gap a w c r (f (a*g) c) ≠ 0) :
    3*(a.natDegree+21*m+2*w.natDegree+u.natDegree)+327 ≤
      151*(u^3 * gap a w c r (f (a*g) c)).natDegree := by
  have d : c.natDegree < (a*g).natDegree := by rw [natDegree_mul ha hg];omega
  have hs : second a w c r (8*(a*g)+13*c) ≠ 0 := by
    intro bad
    apply no_zero (mul_ne_zero ha hg) hc hv hw ac vw d
    rw [show v^6=(g*r)^3 by rw [←rel]; ring]
    unfold second main at bad
    linear_combination g^3*bad
  have b := estimate ha hw hc hr hv hg hm hmv hA rel hz hs
  rw [natDegree_mul (pow_ne_zero _ hu) hz,natDegree_pow]
  omega

/-- The unbalanced sheet has a larger lower bound. -/
theorem unbalanced {b q m : ℤ} (hb : -q ≤ b) (hm : -2*m ≤ b) :
    6*(b+max q (max (2*m+3*q) (3*m+4*q))) ≤ 25*(3*b+max (3*q) (6*m+2*q)) := by
  omega

#print axioms degree_bound
#print axioms unbalanced
end ThreeCubesResearch.ICN.Hall.Barrier
