import Dec30QCDnsBuild

/-! The only possible common primes lie in one fixed resultant, and the step avoids them all. -/
namespace ThreeCubesResearch.QC

namespace Dns

open CubicPath PrimeDenominatorForms CubicValueCRT Spl

variable {n i j h k u v w a b c d s t : ℤ} {p M : ℕ}

def avoid (n u v c d : ℤ) := (d*u-c)^3+n^2*(d*v)^3

theorem coprime_step (g : avoid n u v c d ∣ w) :
    IsCoprime ((u+c*w)^3+n^2*v^3) (1+d*w) := by
  obtain ⟨z,p⟩ := g
  have e : IsCoprime (1+d*w) (avoid n u v c d) := ⟨1,-d*z,by linear_combination d*p⟩
  have h : d*(u+c*w) ≡ d*u-c [ZMOD 1+d*w] :=
    Int.modEq_iff_dvd.mpr ⟨-c,by ring⟩
  have f : d^3*((u+c*w)^3+n^2*v^3) ≡ avoid n u v c d [ZMOD 1+d*w] := by
    rw [show d^3*((u+c*w)^3+n^2*v^3)=(d*(u+c*w))^3+n^2*(d*v)^3 by ring]
    exact (h.pow 3).add_right _
  exact (transfer_coprime e (Int.modEq_iff_dvd.mp f)).of_mul_right_right.symm

theorem large_step (nz : n ≠ 0) (hd : 0 < d) (ha : 0 < a) (L : ℕ) :
    ∃ w : ℤ, (L:ℤ) < w ∧ a ∣ w ∧ ∃ z : ℤ, 1+d*w=1+n^2*z^3 := by
  let x := a*((L:ℤ)+1)
  have v : (L:ℤ) < x := lt_of_lt_of_le (by omega : (L:ℤ) < L+1)
    (le_mul_of_one_le_left (by omega) (by omega : 1 ≤ a))
  have e : 1 ≤ n^2*d^2 := by
    have : 0 < n^2*d^2 := by positivity
    omega
  refine ⟨n^2*d^2*x^3,?_,dvd_mul_of_dvd_right
    ((dvd_mul_right a ((L:ℤ)+1)).trans (dvd_pow_self x (by decide : 3≠0))) _,
    d*x,by ring⟩
  have f : 1 ≤ x := by omega
  have g : x ≤ x^3 := by simpa using pow_le_pow_right₀ f (by decide : 1≤3)
  exact (v.trans_le g).trans_le (le_mul_of_one_le_left (by omega) e)

#print axioms coprime_step
#print axioms large_step

end Dns

end ThreeCubesResearch.QC
