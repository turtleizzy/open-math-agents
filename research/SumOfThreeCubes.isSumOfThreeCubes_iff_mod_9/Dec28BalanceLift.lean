import Dec28BalanceRoot

/-! Forcing the moving cofactor to have any eligible divisor away from the chart constants. -/
namespace ThreeCubesResearch.CubicBalance

open NormGrid

variable {m n C D q j r : ℤ} {U : Vec ℤ}

theorem reduce_square (h : mul n U U = ⟨C,-D,0⟩) (root : m∣n-q^3) :
    ev q U ^ 2 ≡ C-D*q [ZMOD m] := by
  have e := eval_mul n q U U
  rw [h,show ev q ⟨C,-D,0⟩=C-D*q by unfold ev;ring] at e
  rw [Int.modEq_iff_dvd,e,sq,add_sub_cancel_left]
  exact dvd_mul_of_dvd_left root _

theorem hit_norm (h : mul n U U = ⟨C,-D,0⟩) (root : m∣n-q^3)
    (sqj : j^2 ≡ -3 [ZMOD m])
    (er : j*C*r ≡ (C+D*q)*ev q U [ZMOD m]) :
    m∣N n (G n C D r) := by
  have f : -3*(C*r)^2 ≡ (C+D*q)^2*(C-D*q) [ZMOD m] := by
    rw [mul_assoc] at er
    have u := er.pow 2
    rw [mul_pow j,mul_pow (C+D*q)] at u
    exact (sqj.symm.mul_right _).trans (u.trans ((reduce_square h root).mul_left _))
  have e : ev q (G n C D r) =
      (C+D*q)^2*(C-D*q)-(-3)*(C*r)^2-D^3*(n-q^3) := by
    unfold ev G W
    ring
  apply divides_norm root
  rw [e]
  exact dvd_sub f.dvd (dvd_mul_of_dvd_right root _)

theorem root_lift (h : mul n U U = ⟨C,-D,0⟩) (root : m∣n-q^3)
    (sqj : j^2 ≡ -3 [ZMOD m]) (cp : IsCoprime m (j*C)) :
    ∃ r : ℤ, ∀ z : ℤ, r ≡ z [ZMOD m] → m∣N n (G n C D z) := by
  obtain ⟨u,v,t⟩ := cp
  let f := (C+D*q)*ev q U
  have g : j*C*(v*f) ≡ f [ZMOD m] :=
    Int.modEq_iff_dvd.mpr ⟨u*f,by linear_combination -f*t⟩
  exact ⟨v*f,fun z e => hit_norm h root sqj ((e.symm.mul_left _).trans g)⟩

#print axioms root_lift

end ThreeCubesResearch.CubicBalance
