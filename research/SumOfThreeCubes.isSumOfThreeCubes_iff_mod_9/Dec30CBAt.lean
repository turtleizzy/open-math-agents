import Dec30CBFamily

/-! All three input entries pass the local cube tests at the level and at any additional fixed modulus. -/

namespace ThreeCubesResearch.Bridge

open NX.Toric

set_option maxHeartbeats 2500000

namespace Family

variable {k b r n z M : ℤ}

theorem local_factor (e : b=k^3-1) (m : 9*M ∣ k)
    (n0 : n=z^3+b*(k*r)^3) (cz : IsCoprime z (k*r)) (bz : IsCoprime z b) :
    Local (3*M*n) b := by
  have ckr : IsCoprime (k*r) n := by
    rw [show n=z^3+b*(k*r)^2*(k*r) by linear_combination n0]
    exact cz.symm.pow_right.add_mul_right_right _
  have cm : IsCoprime (9*M) n := ckr.of_isCoprime_of_dvd_left (dvd_mul_of_dvd_left m r)
  have c3 : IsCoprime 3 n := cm.of_isCoprime_of_dvd_left ⟨3*M,by ring⟩
  have cn : IsCoprime z n := by
    rw [show n=b*(k*r)^3+z^2*z by linear_combination n0]
    exact (bz.mul_right cz.pow_right).add_mul_right_right _
  have i : Local n ((k*r)^3*b) := away_cube (s:= -z)
    ⟨1,by linear_combination -n0⟩ cn.neg_left c3
  have j : Local (9*M) (-b) := by
    apply deep (dvd_mul_right _ _)
    rw [e,show -(k^3-1)-1= -k^3 by ring]
    exact dvd_neg.mpr (m.trans (dvd_pow_self _ (by decide)))
  have h : Local (9*M) b := by simpa only [neg_neg] using j.neg
  exact (h.crt (i.unscale ckr) cm).lower ⟨3,by ring⟩

theorem all_local (e : b=k^3-1) (m : 9*M ∣ k)
    (n0 : n=z^3+b*(k*r)^3) (cz : IsCoprime z (k*r)) (bz : IsCoprime z b)
    (bn : b≠0) (rn : r≠0) (zn : z≠0) :
    Primitive (b*r^3) (b^2*r^3) (z^3) ∧
    Full (3*M*n) (b*r^3) (b^2*r^3) (z^3) (b*r^2*z) := by
  have h := local_factor e m n0 cz bz
  have cr : IsCoprime z r := cz.of_isCoprime_of_dvd_right (dvd_mul_left r k)
  have u : IsCoprime (b^2*r^3) (z^3) := (bz.symm.pow_left.mul_left cr.symm.pow_left).pow_right
  refine ⟨primitive u,⟨by positivity,?_⟩,⟨by positivity,?_⟩,by positivity,Local.exact_cube _ _⟩
  · rw [mul_comm b];exact h.scale r
  rw [mul_comm (b^2),pow_two b]
  exact (h.mul h).scale r

#print axioms local_factor
#print axioms all_local
end Family

end ThreeCubesResearch.Bridge
