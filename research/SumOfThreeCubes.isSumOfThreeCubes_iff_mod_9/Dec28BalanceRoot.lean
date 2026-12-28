import Dec28BalanceRow

/-! Integral outputs and the option to transfer a norm divisor into the pair. -/
namespace ThreeCubesResearch.CubicBalance

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer

variable {n C D r M m w d Y : ℤ} {U : Vec ℤ} {T V : Eis}

theorem Data.coprime_A (h : Data n C D U) : IsCoprime D (A n C D) := by
  obtain ⟨u,v,e⟩ := h.cop.pow_right (n:=3)
  exact ⟨u-v*n*D^2,v,by unfold A;linear_combination e⟩

theorem Data.coprime_W (h : Data n C D U) : IsCoprime D (W n C D) := by
  obtain ⟨u,v,e⟩ := h.cop.pow_right (n:=3)
  exact ⟨u+v*n*D^2,v,by unfold W;linear_combination e⟩

theorem Data.specialize (h : Data n C D U)
    (dw : W n C D=T.norm*w)
    (div : A n C D ^ 2*T.norm*M∣r) (root : D∣C+3*r^2) :
    ∃ Y d : ℤ, ∃ V : Eis, Row n C D r Y d T V U ∧
      C ≡ D*Y [ZMOD M] ∧ w ≡ D^3*d [ZMOD M] ∧ Rel M 1 V := by
  have ct : IsCoprime D T.norm := h.coprime_W.of_isCoprime_of_dvd_right ⟨w,dw⟩
  have am : A n C D ^ 2*M∣r := by
    apply dvd_trans _ div
    exact mul_dvd_mul (dvd_mul_right ..) (dvd_refl _)
  have a : A n C D*M∣r := (mul_dvd_mul (dvd_pow_self _ (by decide : 2≠0)) (dvd_refl M)).trans am
  obtain ⟨Y,hy,ey⟩ := select_Y a root
  obtain ⟨d,hd,ed⟩ := select_d div root dw (h.coprime_A.pow_right.mul_right ct)
  obtain ⟨V,hv,ev⟩ := psi_quotient am U
  exact ⟨Y,d,V,row_of_equations h hy hd hv,ey,ed,ev⟩

theorem Row.transfer (h : Row n C D r Y d 1 V U)
    (k : ℤ) (e : d=T.norm*k) : Row n C D r Y k T V U := by
  refine ⟨h.base,?_,h.pair,?_⟩
  · rw [h.factor,e,map_one];ring
  rw [h.eq,e,one_mul,map_mul];ring

#print axioms Data.specialize
#print axioms Row.transfer

end ThreeCubesResearch.CubicBalance
