import Dec30NXSupport

/-! A cubic and a quadratic residue enforce the two denominator divisibilities. -/

namespace ThreeCubesResearch.NX
open MarkedShift Dec27GE GUCone.Approx

set_option maxHeartbeats 2000000

namespace SplitShift
variable {n g B P t a v A J m b l d i : ℤ}

theorem numerator_dvd (hc : IsCoprime B g) (hp : P = B^3*t^2+3*g*a)
    (hi : i^2 ≡ -g [ZMOD B^2]) (ht : P*t ≡ 2*g*i [ZMOD B^2]) :
    B^2 ∣ 9*a^2*t^2 + 4*g := by
  have e : g*(3*a*t) ≡ g*(2*i) [ZMOD B^2] := by
    rw [show g*(2*i) = 2*g*i by ring]
    exact (Int.modEq_iff_dvd.mpr (show B^2 ∣ P*t-g*(3*a*t) from
      ⟨B*t^3,by rw [hp]; ring⟩)).trans ht
  have f : 9*a^2*t^2 ≡ 4*(-g) [ZMOD B^2] := by
    rw [show 9*a^2*t^2 = (3*a*t)^2 by ring]
    exact ((cancel hc.pow_left e).pow 2).trans <| by
      rw [show (2*i)^2 = 4*i^2 by ring]
      exact hi.mul_left 4
  simpa only [mul_neg,sub_neg_eq_add] using f.symm.dvd

theorem difference_dvd (hn : n = t^3+g*v)
    (ct : IsCoprime B (3*t)) (ht : t^3 ≡ -8*n [ZMOD B])
    (hd : B^2 ∣ 9*a^2*t^2 + 4*g) : B ∣ 2*a^2*v-t := by
  apply ct.pow_right.dvd_of_dvd_mul_left (y := (3*t)^2)
  have h : B ∣ 2*v*(9*a^2*t^2+4*g)-(t^3- -8*n) :=
    dvd_sub (dvd_mul_of_dvd_right (dvd_trans (dvd_pow_self B (by decide : 2≠0)) hd) _) ht.symm.dvd
  rwa [show (3*t)^2*(2*a^2*v-t) = 2*v*(9*a^2*t^2+4*g)-(t^3- -8*n) by
    linear_combination 8*hn]

theorem make (hn : n = t^3+g*v) (hp : P = B^3*t^2+3*g*a)
    (hc : IsCoprime B g) (ct : IsCoprime B (3*t))
    (hi : i^2 ≡ -g [ZMOD B^2]) (ht : P*t ≡ 2*g*i [ZMOD B^2])
    (hu : t^3 ≡ -8*n [ZMOD B]) :
    ∃ A J : ℤ, SplitShift n g B P t a v A J := by
  have hd := numerator_dvd hc hp hi ht
  obtain ⟨D,hD⟩ := difference_dvd hn ct hu hd
  obtain ⟨k,hk⟩ := hd
  exact ⟨3*a*D,B^4*v^2-k,hn,hp,by rw [hD];ring,by linear_combination hk⟩

#print axioms make
end SplitShift

end ThreeCubesResearch.NX
