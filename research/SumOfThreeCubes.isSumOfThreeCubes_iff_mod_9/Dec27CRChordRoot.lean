import Dec27CRChordInverse
import Mathlib.Algebra.Squarefree.Basic

/-! Primitive rational directions of the quartic have a restricted denominator. -/
namespace ThreeCubesResearch.CubicReturn.Chord

theorem bound {s d z a b : ℤ} (hb : b ≠ 0) (cp : IsCoprime a b)
    (he : eqn s d z a b) : b^2 ∣ s ∧ a ∣ z^2-1 := by
  constructor
  · let g : ℤ := Int.gcd s (b^2)
    obtain ⟨l,hl⟩ := Int.gcd_dvd_left s (b^2)
    obtain ⟨r,hr⟩ := Int.gcd_dvd_right s (b^2)
    change s=g*l at hl
    change b^2=g*r at hr
    have hg : g≠0 := by
      intro h0
      apply pow_ne_zero 2 hb
      rw [hr,h0,zero_mul]
    have hp : IsCoprime l r := by
      refine ⟨Int.gcdA s (b^2),Int.gcdB s (b^2),?_⟩
      apply mul_left_cancel₀ hg
      have h := Int.gcd_eq_gcd_ab s (b^2)
      change g= _ at h
      linear_combination -h-Int.gcdA s (b^2)*hl-Int.gcdB s (b^2)*hr
    have h : 3*(l*a^2+z*r)^2-4*l*d*a*b*r+(1-4*z^2)*r^2=0 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hg)
      unfold eqn at he
      rw [show b^4=(b^2)^2 by ring,show b^3=b*b^2 by ring,hl,hr] at he
      linear_combination he
    have hbr : r∣b^2 := ⟨g,by rw [hr]; ring⟩
    have hca : IsCoprime r a :=
      (show IsCoprime (b^2) a from cp.symm.pow_left).of_isCoprime_of_dvd_left hbr
    have hco : IsCoprime r (l*a^2+z*r) := by
      obtain ⟨i,j,e⟩ := hp.symm.mul_right (show IsCoprime r (a^2) from hca.pow_right)
      exact ⟨i-j*z,j,by linear_combination e⟩
    have h3 : r∣3 := by
      apply (show IsCoprime r ((l*a^2+z*r)^2) from hco.pow_right).dvd_of_dvd_mul_right
      exact ⟨4*l*d*a*b-(1-4*z^2)*r,by linear_combination h⟩
    have hrb : r∣b := ((Int.prime_three.squarefree.squarefree_of_dvd h3).dvd_pow_iff_dvd
        (by decide : 2 ≠ (0:ℕ))).mp hbr
    have h9 : r^2∣3 := by
      apply (show IsCoprime (r^2) ((l*a^2+z*r)^2) from hco.pow).dvd_of_dvd_mul_right
      obtain ⟨w,rfl⟩ := hrb
      exact ⟨4*l*d*a*w-(1-4*z^2),by linear_combination h⟩
    have hu : IsUnit r := Int.prime_three.squarefree r (by simpa [pow_two] using h9)
    rw [hr,hl]
    exact mul_dvd_mul_left g (hu.dvd)
  · apply (show IsCoprime a (b^4) from cp.pow_right).dvd_of_dvd_mul_right
    refine ⟨3*s^2*a^3+6*s*a*z*b^2-4*s*d*b^3,?_⟩
    unfold eqn at he
    linear_combination -he

theorem root_bound {x y z : ℤ} {u : ℚ} (h : From u x y z) :
    (u.den:ℤ)^2 ∣ x+y ∧ u.num ∣ z^2-1 := by
  have hb : (u.den:ℤ) ≠ 0 := by exact_mod_cast u.den_ne_zero
  exact bound hb u.isCoprime_num_den ((fraction (a:=u.num) hb x y z).mp
    (by rw [Int.cast_natCast,Rat.num_div_den]; exact h))

#print axioms bound
#print axioms root_bound

end ThreeCubesResearch.CubicReturn.Chord
