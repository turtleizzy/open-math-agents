import Dec27TransferCleanNear

/-! A rotation adapted to the norm divisor. -/
namespace ThreeCubesResearch.ResidualTransfer
open EisensteinResidual QuadraticAlgebra

variable {C : Eis} {m d x y : ℤ}

theorem cop_mod (hc : IsCoprime m x) (e : x ≡ y [ZMOD m]) : IsCoprime m y := by
  obtain ⟨v,hv⟩ := Int.modEq_iff_dvd.mp e
  rw [show y=x+v*m by linarith]
  exact hc.add_mul_right_right v

def axis (C : Eis) : ℤ := 2*C.re-C.im
def difference (C : Eis) : ℤ := C.re-C.im

theorem Primitive.invertible (hc : Primitive C) (h : m∣C.norm) (ht : IsCoprime m 3) :
    IsCoprime m (ell C) ∧ IsCoprime m (axis C) ∧ IsCoprime m (difference C) := by
  obtain ⟨v,hv⟩ := h
  rw [norm_formula] at hv
  obtain ⟨u,w,hw⟩ := hc.coords
  have hx : IsCoprime m C.re :=
    ⟨v*w^2,u^2*C.re+2*u*w*C.im+w^2*(C.im-C.re),by
      linear_combination (u*C.re+w*C.im+1)*hw-w^2*hv⟩
  have hz : IsCoprime m C.im :=
    ⟨v*u^2,w^2*C.im+2*u*w*C.re+u^2*(C.re-C.im),by
      linear_combination (u*C.re+w*C.im+1)*hw-u^2*hv⟩
  have a : IsCoprime m (ell C*ell C) := cop_mod ((ht.mul_right hx).mul_right hz)
    (Int.modEq_iff_dvd.mpr ⟨v,by unfold ell; linear_combination hv⟩)
  have r : IsCoprime m (axis C*axis C) := cop_mod ((ht.mul_right hz).mul_right hz).neg_right
    (Int.modEq_iff_dvd.mpr ⟨4*v,by unfold axis; linear_combination 4*hv⟩)
  have g : IsCoprime m (difference C*difference C) := cop_mod (hx.mul_right hz).neg_right
    (Int.modEq_iff_dvd.mpr ⟨v,by unfold difference; linear_combination hv⟩)
  exact ⟨a.of_mul_right_left,r.of_mul_right_left,g.of_mul_right_left⟩

def pivot (C : Eis) (d : ℤ) : Eis := (ell C:Eis)*C + (d:Eis)*star C
def error (C : Eis) (d : ℤ) (U : Eis) := ell (C*star U^2)-d*U.norm

theorem pivot_norm (C : Eis) (d : ℤ) :
    (pivot C d).norm=ell C*d*axis C^2+(ell C-d)^2*C.norm := by
  simp [pivot,ell,axis,norm_formula]
  ring

theorem pivot_error (C : Eis) (d : ℤ) :
    error C d (pivot C d)=C.norm*(ell C^2-d^2)*(d+C.re-2*C.im) := by
  rw [error,pivot_norm]
  simp [pivot,ell,axis,norm_formula,sq]
  ring

#print axioms Primitive.invertible
#print axioms pivot_error

end ThreeCubesResearch.ResidualTransfer
