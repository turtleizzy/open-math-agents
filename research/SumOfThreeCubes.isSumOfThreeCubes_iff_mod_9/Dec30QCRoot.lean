import Dec30QCCusp
import Dec26RationalReciprocity
import Mathlib.Tactic.FieldSimp

/-! A cubic residue test at a mark of the quintic chart. The common divided
factor is allowed to contain an arbitrary power of the test prime. -/
namespace ThreeCubesResearch.QC

variable {K : Type*} [Field K]

theorem cusp_root {b z n r t : K}
    (h2 : (2:K) ≠ 0) (h3 : (3:K) ≠ 0) (hb : b ≠ 0) (hn : n ≠ 0)
    (hr : r ≠ 0) (hz : z = 0 → t ≠ 0)
    (he : reduced (b^3) (b^3) z (n*r^3) 0 t = 0) :
    ∃ w : K, w^3=n := by
  have h8 : (8:K) ≠ 0 := by
    rw [show (8:K)=2^3 by ring]
    exact pow_ne_zero 3 h2
  have h9 : (9:K) ≠ 0 := by
    rw [show (9:K)=3^2 by ring]
    exact pow_ne_zero 2 h3
  have he' : 8*(n*r^3)^2*((z*r)^3*n+(9*b^4*t)^3)^2*
      ((2*z*r)^3*n-(9*b^4*t)^3)=0 := by
    rw [cusp] at he
    linear_combination he
  have ht : (z*r)^3*n+(9*b^4*t)^3=0 ∨ (2*z*r)^3*n-(9*b^4*t)^3=0 := by
    rw [mul_assoc] at he'
    have hnz : 8*(n*r^3)^2≠0 :=
      mul_ne_zero h8 (pow_ne_zero 2 (mul_ne_zero hn (pow_ne_zero 3 hr)))
    rcases mul_eq_zero.mp ((mul_eq_zero.mp he').resolve_left hnz) with h|h
    · exact Or.inl (eq_zero_of_pow_eq_zero h)
    · exact Or.inr h
  have hzr : z ≠ 0 := by
    intro h
    have hnt := mul_ne_zero (mul_ne_zero h9 (pow_ne_zero 4 hb)) (hz h)
    simp [h,hnt] at ht
  rcases ht with h|h
  · refine ⟨-(9*b^4*t)/(z*r),?_⟩
    rw [div_pow,div_eq_iff (pow_ne_zero 3 (mul_ne_zero hzr hr))]
    linear_combination -h
  · refine ⟨(9*b^4*t)/(2*z*r),?_⟩
    rw [div_pow,div_eq_iff (pow_ne_zero 3 (mul_ne_zero (mul_ne_zero h2 hzr) hr))]
    linear_combination -h

theorem finite_root {a b n r s : K}
    (h2 : (2:K) ≠ 0) (h3 : (3:K) ≠ 0) (hb : b ≠ 0)
    (hs : s ≠ 0) (ha : a^3=b^3) (he : pNum a b (n*r^3) s = 0) :
    ∃ w : K, w^3=n := by
  unfold pNum at he
  rw [ha,sub_self,mul_zero,center] at he
  have ht : s^3+n*r^3=0 := by
    apply eq_zero_of_pow_eq_zero (n:=2)
    exact (mul_eq_zero.mp he).resolve_left (by
      exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr
        (pow_ne_zero _ (mul_ne_zero h2 (pow_ne_zero 6 h3))))
        (pow_ne_zero _ (pow_ne_zero 3 hb))) (pow_ne_zero _ hs))
  have hr : r≠0 := by
    intro h
    simp [h,hs] at ht
  refine ⟨-s/r,?_⟩
  rw [div_pow,div_eq_iff (pow_ne_zero 3 hr)]
  linear_combination -ht

theorem cop_ne {p : ℕ} [Fact p.Prime] {a b : ℤ}
    (co : IsCoprime a b) (ha : (a:ZMod p)=0) : (b:ZMod p)≠0 := by
  obtain ⟨u,v,h⟩ := co
  have he := congrArg (Int.cast : ℤ → ZMod p) h
  intro hb
  simp [ha,hb] at he

#print axioms cusp_root
#print axioms finite_root

end ThreeCubesResearch.QC
