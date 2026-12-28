import Dec28MarkedSetup

/-! Only the two real inequalities and a coprimality test remain after the curve is fixed. -/
namespace ThreeCubesResearch.CubicBalance

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer

variable {n k C D t Y d β : ℤ} {P M : ℕ} {U : Vec ℤ} {T : Eis}
variable {a b c i v L : ℤ} {S : Eis}

def Fits (n L k : ℤ) (T : Eis) :=
  80*(|n| +2)<k ∧ L*(rawC n k)^2 < (rawD n k)^2*T.norm ∧
    Near L ((rawD n k)^3*T.norm*ell T) ((rawC n k)^3)

theorem Setup.deliver (s : Setup n P M a b c β S)
    (r : Range n P M) (h : Level n) (pl : 0<L)
    (di : 16*(M:ℤ)*S.norm∣i) (dv : 4*(M:ℤ)*S.norm∣v)
    (cp : IsCoprime (normSix n v) (rawGuard n (curve a b c i)))
    (w : Fits n L (curve a b c i) (rotor S n v)) (B : ℤ) : Marked n L B M := by
  obtain ⟨C,D,U,j⟩ := (s.curve_ok i w.1).seed
  have e : c ≡ curve a b c i [ZMOD 16*(M:ℤ)*S.norm] := by
    rw [Int.modEq_iff_dvd,curve,add_sub_cancel_right]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_pow di (by decide)) _)
      (dvd_mul_of_dvd_right di _)
  have obj := cop_mod s.guard (guard_congr (e.of_dvd (dvd_mul_left ..)) n)
  have step := rotor_preserves (dvd_trans (dvd_mul_left (M:ℤ) 4)
    (dvd_trans (dvd_mul_right ..) dv)) S n
  refine j.hit r s.base s.mark (e.of_dvd (dvd_mul_right ..))
    step ?_ pl (j.chart.window w.2.1 w.2.2) B
  have c₁ := norm_six_free (dvd_trans (dvd_mul_left ..) dv) n
  have c₂ := (norm_six_free (dvd_trans (dvd_mul_right ..) dv) n).symm
  apply local_of_roots r
  · rw [rotor_norm]
    exact (roots_of_good r h s.good).mul (roots_six ..) c₁
  · rw [rotor_norm]
    have := s.good.pos
    unfold normSix
    positivity
  · rw [rotor_norm]
    have m := obj.mul_left cp
    rw [j.chart.guard_eq] at m
    exact m.of_mul_right_right
  rw [rotor_norm]
  exact (full_free r s.good).mul_left c₂

#print axioms Setup.deliver

end ThreeCubesResearch.CubicBalance
