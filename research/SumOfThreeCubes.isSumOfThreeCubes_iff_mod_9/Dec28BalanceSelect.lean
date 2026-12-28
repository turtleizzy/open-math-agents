import Dec28BalanceDivide

/-! Integral base and moving cofactor with simultaneous congruences. -/
namespace ThreeCubesResearch.CubicBalance

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer

variable {n C D r m M w : ℤ}

theorem select_d (h : A n C D ^ 2*m*M∣r) (root : D∣C+3*r^2)
    (e : W n C D=m*w) (cp : IsCoprime D (A n C D ^ 2*m)) :
    ∃ d : ℤ, N n (G n C D r) = A n C D ^ 2*m*(D^3*d) ∧
      w ≡ D^3*d [ZMOD M] := by
  obtain ⟨l,hl⟩ := (norm_change h n C D).dvd
  have eq : N n (G n C D r)=A n C D ^ 2*m*(w+M*l) := by
    rw [e] at hl
    linear_combination hl
  have g := norm_D n root
  rw [eq] at g
  obtain ⟨d,hd⟩ := (cp.pow_left (m:=3)).dvd_of_dvd_mul_left g
  exact ⟨d,by rw [eq,hd],Int.modEq_iff_dvd.mpr ⟨l,by rw [←hd];ring⟩⟩

theorem select_Y (h : A n C D * M ∣ r) (root : D∣C+3*r^2) :
    ∃ Y : ℤ, C*A n C D ^ 2+3*r^2*B n C D r ^ 2 = D*A n C D ^ 2*Y ∧
      C ≡ D*Y [ZMOD M] := by
  obtain ⟨v,hv⟩ := h
  let t := M*v*B n C D r
  have cp : D∣B n C D r - A n C D := by
    rw [show B n C D r-A n C D=C^2*(C+3*r^2)-D*(2*n*D^2) by unfold B A;ring]
    exact dvd_sub (dvd_mul_of_dvd_right root _) (dvd_mul_right ..)
  have c : r ≡ t [ZMOD D] := by
    have f := (Int.modEq_iff_dvd.mpr cp).mul_left (M*v)
    rw [show M*v*A n C D=r by rw [hv];ring] at f
    exact f
  obtain ⟨Y,hy⟩ := (((c.pow 2).mul_left 3).add_left C).dvd_iff.mp root
  have u : A n C D*t=r*B n C D r := by
    unfold t
    rw [hv];ring
  refine ⟨Y,?_,Int.modEq_iff_dvd.mpr ?_⟩
  · linear_combination (A n C D)^2*hy - 3*(A n C D*t+r*B n C D r)*u
  rw [←hy,add_sub_cancel_left]
  have dv : M∣t := dvd_mul_of_dvd_left (dvd_mul_right ..) _
  exact dvd_mul_of_dvd_right (dv.trans (dvd_pow_self _ (by decide : 2≠0))) _

#print axioms select_d
#print axioms select_Y

end ThreeCubesResearch.CubicBalance
